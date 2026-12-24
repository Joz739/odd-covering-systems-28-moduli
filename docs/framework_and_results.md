# 证明框架与关键数值（2026-12-23）

## 0. 一句话

**定理**（`Erdos7.odd_covering_card_ge_twenty_eight`, Erdos7Main28.lean）：设有限个同余类覆盖 ℤ，模数两两不同、全奇且 >1，则模数个数 ≥ 28。

证明链：极小覆盖子系 → 算术 Simpson/BF 计数不等式 k ≥ 1 + c(Q) → 结构约束（Q≥945, ω(Q)≥3, τ(Q)≥k+1）→
有限前沿 21 个候选 Q → 20 个用密度+模3加权排除 → Q=10395,k=27 用 CRT 平移+8 情形权证书排除 → k≥28。
最后用 Lean 4 纯核（无 sorry / 无 native_decide / 仅 propext, Classical.choice, Quot.sound）逐段验证。

## 1. 证明链与 Lean 文件

| 层 | 文件 | 主定理 / 内容 | 规模 | 时间 |
|---|---|---:|---:|---:|
| 几何 Simpson | Erdos7SimpsonGen.lean | `simpson_geometric`：任意有限指标集的子立方体覆盖不等式（BBMST App.A Thm A.1 形式） | 788 行 / 35147 B | 56.7 s |
| 算术 BF 桥 | Erdos7BF.lean | `bf_inequality`: 极小、互异、奇覆盖系 ⇒ `1 + bfCost (univ.lcm m) ≤ Fintype.card ι` | 580 行 / 27051 B | 20.0 s |
| 前沿枚举与数值 | Erdos7Frontier.lean | `frontier_enum`（21 候选完备性）；`cand_density`, `cand_w3`; `bfCost_10395=26`; `divisors_card_10395=32`; `dens10395` | 446 行 / 21353 B | 28.7 s |
| 覆盖级排除 | Erdos7FrontierCover.lean | `no_cover_of_candidate`: Q∈candList, Q≠10395 ⇒ False（密度逼出 3 + 模3加权 W≥2 vs W₃*(Q)<2） | 167 行 / 8183 B | 20.5 s |
| 10395 证书 | Erdos7Cert10395.lean | `no_cover_10395`: lcm=10395 的 27 类覆盖不存在（8 情形权证书） | 633 行 / 28038 B | 28.6 s |
| 总装 | Erdos7Main28.lean | `odd_covering_card_ge_twenty_eight` | 99 行 / 4480 B | 16.7 s |

合计 2713 行 / 124252 B。全部 exit 0；`#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`。
复验记录：`lean/FULL_VERIFICATION_2026-12-23.log`（含 6 个 SHA-256）。详见 `verification_report.md`。

依赖说明：Erdos7Main.lean（既有，未动）提供 `odd_covering_lcm_ge_945`、`odd_covering_omega_ge_three`、
`one_le_sum_recip_of_covering`、`one_le_weighted_sum_mod_three` 及密度/除子计数引理；Erdos7BFConditional.lean
提供 `bfCost` 定义与旧的条件结果。

## 2. 关键数值（全部由内核 `decide +kernel` 复核）

- 21 个候选：2835, 4725, 6615, 7875, 8505, 10395, 11025, 14175, 19845, 22275, 23625, 25515, 33075, 39375, 40095, 42525, 59535, 70875, 76545, 127575, 229635。
- 除 10395 外 20 个：Σ_{d|Q,1<d,d≠3} Q/d < Q 且 W₃*(Q) < 2。
- 10395：Σ_{d|10395,d>1,d≠3} Q/d=68/77<1；W₃*(10395)=829/385≈2.153>2（故须精细证书）。
- c(10395)=26, τ(10395)=32。avail 27 个除子；Σ_{avail} 10395/d = 4671；
  全四素情形 refinedCap 和 = 3882 < 4320 = total。
- 8 情形 total：{3}:6930, {3,5}:5544, {3,7}:5940, {3,11}:6300, {3,5,7}:4752, {3,5,11}:5040, {3,7,11}:5400, 全四:4320。
- bfCost Q = Σ_{p|Q} Q.factorization p*(p−1)；bfCost 10395=6+4+6+10=26。

## 3. 定理陈述（原文摘录）

- `simpson_geometric (A : Finset (Subcube ι S)) (hA : IsMinimalCover A) (I : Finset ι) (hI : I ⊂ fixedCoords A) :
    ∑ i ∈ fixedCoords A \ I, (Fintype.card (S i) - 1) + 1 ≤ (A.filter (fun H => ¬ H.F ⊆ I)).card`
- `bf_inequality … : 1 + bfCost (Finset.univ.lcm m) ≤ Fintype.card ι`
- `frontier_enum {Q} (hodd: Odd Q) (hω: 3 ≤ Q.primeFactors.card) (hQ: 945 ≤ Q) (hc: bfCost Q ≤ 26) (hτ: bfCost Q + 2 ≤ (Nat.divisors Q).card) : Q ∈ candList`
- `no_cover_of_candidate … (hQ : univ.lcm m ∈ candList) (hne : univ.lcm m ≠ 10395) : False`
- `no_cover_10395 … (hlcm : Finset.univ.lcm m = 10395) (hcard : Fintype.card ι = 27) : False`
- `odd_covering_card_ge_twenty_eight … : 28 ≤ Fintype.card ι`

## 4. 边界

- 这是下界 28 的证明，不声称解决 Erdős–Selfridge 猜想（问题 7）。
- 未做系统性优先权认定；见 priority_search_report.md（截至 2026-12-23 的检索未见同型结论）。
- 论文中的 17 条参考文献的全部信息已逐条对照 Crossref/arXiv/出版社页面（见 references.bib）。
