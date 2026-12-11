# 交接核验与汇总（Lean 4）

两台计量器在交班时都可能上报相同数字：有时是**同一源事件的重传**，有时是**确实测了两次**。
本工程用 Lean 4 交付交接核验与汇总：以**源事件编号**区分两者，证明重传对总量无影响、
不同真实事件不会被吞；移交侧缺末尾读数时核验继续消费另一侧并保留未决区间状态，
补到后不重计已结算的值；交接双方归属矛盾时指出双方来源，其余合法读数照常保留。

证明（`Handover/Proofs.lean`）与可执行检查（`Handover/Fast.lean`、`Main.lean`）
**共用同一版输入定义**（`Handover/Model.lean` 的 `Reading` / `VState` / `step` / `run`）。

## 目录结构

```
lean-toolchain          -- leanprover/lean4:v4.19.0
lakefile.toml
Handover.lean           -- 库入口
Handover/
  Model.lean            -- 输入定义 Reading（计量器/上报侧/班次/源事件号/读数）、
                           核验状态机 step/run、汇总函数、良构不变量 WF
  Proofs.lean           -- 全部定理（见下）
  Gen.lean              -- 本地确定性事件生成器（同一生成器产出全量/截尾/补回）
  Cases.lean            -- 两台计量器的小用例 + 构建期 decide 内核核对
  Fast.lean             -- 数组实现的可执行核验器（O(1)/条，与 step 同逻辑）
Main.lean               -- CLI：small / handover / selfcheck / bench
```

## 语义模型（`Model.step`）

每条输入依次转移核验状态（已结算 / 未决 / 已隔离矛盾）：

1. 事件号**已结算** → 忽略（重传无影响；补到后不重计）；
2. 事件号**已隔离** → 忽略；
3. 未决中有同事件号记录：
   - 同侧同文 → 纯重传，忽略；同侧不同文 → 自相矛盾，隔离并记录双方来源；
   - 异侧且计量器/班次/读数一致 → 核验通过，**结算一次**；
   - 异侧但归属不一致 → 交接双方归属矛盾，隔离并记录双方来源；
4. 否则进入**未决**（移交侧缺末尾读数时，另一侧照常消费，未决区间保留在状态中）。

## 定理（`Handover/Proofs.lean`）

| 定理 | 内容 |
| --- | --- |
| `step_settled_noop` | 已结算事件的重传不改变状态（补到后不重计） |
| `step_conflict_noop` | 已隔离事件的重传不改变状态 |
| `step_pending_self_noop` | 未决读数的同文重传不改变状态 |
| `wf_empty` / `wf_step` / `wf_run` | 良构不变量（三类事件号两两不交、各自唯一）保持 |
| `run_retrans_fixpoint` | `run s (xs ++ xs) = run s xs`：整流重传是不动点，**重传对总量无影响** |
| `run_covers` | 每个被消费的读数必落入 已结算/未决/已隔离 之一，**不会被吞** |
| `two_distinct_events_counted` | 同值但源事件号不同的两条真实读数都计入总量 |
| `backfill_settles_once` | 补到使未决结算且总量恰好增加一个读数，此后重传无效 |
| `step_conflict_preserves` / `conflict_total_unchanged` / `conflict_keeps_pending` | 归属矛盾仅隔离该事件并指出双方来源，其他合法读数保留 |

`Handover/Cases.lean` 另有一组 `example ... := by decide`，构建期即在内核中核对
小用例与截尾/补回演示的期望值（总量、分班值、未决数、补回后不重计等）。

## 可执行检查

- `small`：两台计量器的小记录——同事件号同值重传（不计两次）、同值不同事件号
  （两条都计）、同值不同班次（各归各班）、归属矛盾（指出双方来源，其余保留）；
- `handover`：同一个生成器分别**截去/补回**移交侧末尾 3 条，按班次核对
  已结算值与未决范围，补回后与全量一致，再次补到不重计；
- `selfcheck`：列表模型（被证明的语义）与数组实现对拍 2000 事件 × 5 种流；
- `bench retransmit 33334`：同值重传数据集，100,002 条输入；
- `bench distinct 50000`：同值不同来源数据集，100,000 条输入。

## Windows 验证命令（PowerShell）

```powershell
# 0. 安装工具链（已装 elan 可跳过）
winget install --id Lean.Elan
#    或从 https://elan.lean-lang.org 下载 elan-init.exe
#    首次构建会按 lean-toolchain 自动安装 leanprover/lean4:v4.19.0

# 1. 构建（同时完成 Proofs.lean 全部证明与 Cases.lean 全部 decide 核对）
cd handover
lake build

# 2. 用例与演示
lake exe handover small
lake exe handover handover
lake exe handover selfcheck

# 3. 十万条输入的可执行检查（两组数据集）
lake exe handover bench retransmit 33334
lake exe handover bench distinct 50000

# 4. 峰值内存（RSS）核对，限值 96 MiB
$p = Start-Process -FilePath ".\.lake\build\bin\handover.exe" `
     -ArgumentList 'bench','retransmit','33334' -PassThru -Wait
"retransmit 峰值RSS = {0:N1} MiB" -f ($p.PeakWorkingSet64 / 1MB)
$p = Start-Process -FilePath ".\.lake\build\bin\handover.exe" `
     -ArgumentList 'bench','distinct','50000' -PassThru -Wait
"distinct   峰值RSS = {0:N1} MiB" -f ($p.PeakWorkingSet64 / 1MB)
```

各命令退出码为 0 且输出 `ALL PASS` / `PASS` 即通过。

## 内存预算核算（≤ 96 MiB）

以 `bench distinct 50000`（100,000 条输入）为例：

- 定长索引数组（容量 50,001）：3×Bool + 2×UInt8 + 2×UInt64 ≈ 21 B/事件 ≈ 1 MiB；
- 输入记录（`List`→`Array`，对象共享）：100,000 × ≈64 B ≈ 7 MiB；
- Lean 运行时与二进制：数 MiB。

合计峰值约 20 MiB，远低于 96 MiB。`retransmit`（100,002 条）同量级。

## 本机验证状态

本工程在 Linux（Lean 4.19.0）上已实际构建并运行通过：

- `lake build`：全部证明与构建期 `decide` 核对通过（仅有 Fast.lean 弃用 API 警告）；
- `small` / `handover` / `selfcheck`：全部 `ALL PASS`；
- `bench retransmit 33334`：100,002 条，PASS，峰值 RSS ≈ 17.5 MB；
- `bench distinct 50000`：100,000 条，PASS，峰值 RSS ≈ 19.7 MB。

Windows 下按上文命令复验即可（未在 Windows 本机实测）。
