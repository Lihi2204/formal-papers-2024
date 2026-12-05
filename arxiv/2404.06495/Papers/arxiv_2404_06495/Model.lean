module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan
   Zhang, Ben Fisch, Benjamin Livshits, "$Prooφ$: A ZKP Market Mechanism", arXiv:2404.06495,
   https://arxiv.org/abs/2404.06495. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# ZKP Market Model and Desiderata

This module formalizes the Zero-Knowledge Proof (ZKP) market model and game-theoretic desiderata
from Section 3 (`sec:modeling`, `subsec:desiderata`) of Wenhao Wang, Lulu Zhou, Aviv Yaish,
Fan Zhang, Ben Fisch, and Benjamin Livshits, *"$Proo\varphi$: A ZKP Market Mechanism"*
(`arXiv:2404.06495`, `main.tex:267-397`).

## Main definitions

* `ProverBid`: a prover's bid `(capacity, cost)` (`main.tex:278-280`).
* `MarketOutcome`: allocation and payment outcome of a market round (`main.tex:284-286`).
* `ZKPMarketMechanism`: a direct-revelation ZKP market mechanism (`main.tex:284-286`).
* `userUtility`, `proverUtility`, `socialWelfare`: myopic participant utilities and social welfare
  (`main.tex:302-308`).
* `IsBudgetBalanced`: Definition 1 (`def:budget-balance`, `main.tex:348-351`).
* `IsDSIC`, `IsUserDSIC`, `IsProverDSIC`: Definitions 2–4 (`def:dsic`, `def:uic`, `def:pic`,
  `main.tex:357-370`).
* `IsProverSybilProof`, `IsUserSybilProof`: Definitions 5–6 (`def:prover-sybil-proof`,
  `def:user-sybil-proof`, `main.tex:377-385`).
* `IsUserCollusionResistant`, `IsProverCollusionResistant`: Definitions 7–8
  (`def:user-collusion-resistance`, `def:prover-collusion-resistance`, `main.tex:389-397`).
-/

public section

namespace Papers.arxiv_2404_06495

/-- A prover's bid `(s, p)` consisting of its task capacity `s : ℕ` and unit proving cost `p : ℝ`
(`main.tex:140, 279`). -/
@[ext]
structure ProverBid where
  /-- Number of ZKP tasks the prover can complete in a round (`\capacity`). -/
  capacity : ℕ
  /-- Unit cost to generate one ZKP (`\cost`). -/
  cost : ℝ

/-- The outcome of a single auction round with `n` users and `N` provers (`main.tex:141, 285-286`):
which user tasks are selected, each user's payment, how many tasks each prover is allocated, and
each prover's total payment. -/
@[ext]
structure MarketOutcome (n N : ℕ) where
  /-- Whether user `i`'s task is selected for proving. -/
  userSelected : Fin n → Bool
  /-- Fee collected from user `i`. -/
  userPayment : Fin n → ℝ
  /-- Number of tasks allocated to prover `j`. -/
  proverAlloc : Fin N → ℕ
  /-- Total reward paid to prover `j`. -/
  proverPayment : Fin N → ℝ

/-- A direct-revelation ZKP market mechanism maps any `n` user fee bids and `N` prover bids to a
`MarketOutcome n N` (`main.tex:284-286`). -/
structure ZKPMarketMechanism where
  /-- Mechanism execution rule producing allocations and payments. -/
  run : ∀ {n N : ℕ}, (Fin n → ℝ) → (Fin N → ProverBid) → MarketOutcome n N

/-- Quasilinear utility of a user with true valuation `v` (`main.tex:306`): `v - pay` if selected,
and `-pay` otherwise. -/
@[expose] def userUtility (v : ℝ) (selected : Bool) (pay : ℝ) : ℝ :=
  (if selected then v else 0) - pay

/-- Quasilinear utility of a prover with true unit cost `c` allocated `alloc` tasks for total
payment `pay` (`main.tex:307`): `pay - alloc * c`. -/
@[expose] def proverUtility (c : ℝ) (alloc : ℕ) (pay : ℝ) : ℝ :=
  pay - (alloc : ℝ) * c

@[simp]
theorem userUtility_true (v pay : ℝ) : userUtility v true pay = v - pay := by
  simp [userUtility]

@[simp]
theorem userUtility_false (v pay : ℝ) : userUtility v false pay = -pay := by
  simp [userUtility]

@[simp]
theorem proverUtility_zero (c pay : ℝ) : proverUtility c 0 pay = pay := by
  simp [proverUtility]

/-- Utility of user `i` with true valuation `v` under outcome `out`. -/
@[expose] def outcomeUserUtility {n N : ℕ} (out : MarketOutcome n N) (i : Fin n) (v : ℝ) : ℝ :=
  userUtility v (out.userSelected i) (out.userPayment i)

/-- User utility when the task is selected equals valuation minus payment. -/
theorem outcomeUserUtility_of_selected {n N : ℕ} {out : MarketOutcome n N} {i : Fin n} {v : ℝ}
    (h : out.userSelected i = true) :
    outcomeUserUtility out i v = v - out.userPayment i := by
  simp [outcomeUserUtility, h]

/-- User utility when the task is not selected equals the negation of the payment. -/
theorem outcomeUserUtility_of_not_selected {n N : ℕ} {out : MarketOutcome n N} {i : Fin n} {v : ℝ}
    (h : out.userSelected i = false) :
    outcomeUserUtility out i v = -out.userPayment i := by
  simp [outcomeUserUtility, h]

/-- Explicit conditional form of `outcomeUserUtility`. -/
theorem outcomeUserUtility_eq_ite {n N : ℕ} (out : MarketOutcome n N) (i : Fin n) (v : ℝ) :
    outcomeUserUtility out i v = (if out.userSelected i then v else 0) - out.userPayment i := by
  simp [outcomeUserUtility, userUtility]

/-- Utility of prover `j` with true unit cost `c` under outcome `out`. -/
@[expose] def outcomeProverUtility {n N : ℕ} (out : MarketOutcome n N) (j : Fin N) (c : ℝ) : ℝ :=
  proverUtility c (out.proverAlloc j) (out.proverPayment j)

/-- Explicit payment-minus-cost formula for `outcomeProverUtility`. -/
theorem outcomeProverUtility_eq_sub {n N : ℕ} (out : MarketOutcome n N) (j : Fin N) (c : ℝ) :
    outcomeProverUtility out j c = out.proverPayment j - (out.proverAlloc j : ℝ) * c := by
  simp [outcomeProverUtility, proverUtility]

/-- Prover utility when assigned zero tasks equals the received payment. -/
theorem outcomeProverUtility_of_alloc_zero {n N : ℕ} {out : MarketOutcome n N} {j : Fin N} {c : ℝ}
    (h : out.proverAlloc j = 0) :
    outcomeProverUtility out j c = out.proverPayment j := by
  simp [outcomeProverUtility, h]

/-- Classical social welfare of an outcome given true user valuations `users` and true prover
costs `trueCosts`: total valuation of selected tasks minus total true proving cost of allocated
tasks. -/
@[expose] def socialWelfare {n N : ℕ} (users : Fin n → ℝ) (trueCosts : Fin N → ℝ)
    (out : MarketOutcome n N) : ℝ :=
  (∑ i : Fin n, if out.userSelected i then users i else 0) -
    ∑ j : Fin N, (out.proverAlloc j : ℝ) * trueCosts j

/-- Explicit valuation-minus-cost sum formula for `socialWelfare`. -/
theorem socialWelfare_eq_sub {n N : ℕ} (users : Fin n → ℝ) (trueCosts : Fin N → ℝ)
    (out : MarketOutcome n N) :
    socialWelfare users trueCosts out =
      (∑ i : Fin n, if out.userSelected i then users i else 0) -
        ∑ j : Fin N, (out.proverAlloc j : ℝ) * trueCosts j := by
  rfl

/-- Total fees collected from all users in a round. -/
@[expose] def totalUserPayments {n N : ℕ} (out : MarketOutcome n N) : ℝ :=
  ∑ i : Fin n, out.userPayment i

/-- Explicit sum formula for `totalUserPayments`. -/
theorem totalUserPayments_eq_sum {n N : ℕ} (out : MarketOutcome n N) :
    totalUserPayments out = ∑ i : Fin n, out.userPayment i := by
  rfl

/-- Total payments disbursed to all provers in a round. -/
@[expose] def totalProverPayments {n N : ℕ} (out : MarketOutcome n N) : ℝ :=
  ∑ j : Fin N, out.proverPayment j

/-- Explicit sum formula for `totalProverPayments`. -/
theorem totalProverPayments_eq_sum {n N : ℕ} (out : MarketOutcome n N) :
    totalProverPayments out = ∑ j : Fin N, out.proverPayment j := by
  rfl

/-- Sum of utilities of all users under true valuations `users`. -/
@[expose] def totalUserUtility {n N : ℕ} (users : Fin n → ℝ) (out : MarketOutcome n N) : ℝ :=
  ∑ i : Fin n, outcomeUserUtility out i (users i)

/-- Explicit sum formula for `totalUserUtility`. -/
theorem totalUserUtility_eq_sum {n N : ℕ} (users : Fin n → ℝ) (out : MarketOutcome n N) :
    totalUserUtility users out = ∑ i : Fin n, outcomeUserUtility out i (users i) := by
  rfl

/-- Sum of utilities of all provers under true unit costs `trueCosts`. -/
@[expose] def totalProverUtility {n N : ℕ} (trueCosts : Fin N → ℝ)
    (out : MarketOutcome n N) : ℝ :=
  ∑ j : Fin N, outcomeProverUtility out j (trueCosts j)

/-- Classical social welfare decomposes as total user utility plus total prover utility plus
auctioneer budget surplus. -/
theorem socialWelfare_eq_utilities_add_surplus {n N : ℕ} (users : Fin n → ℝ)
    (trueCosts : Fin N → ℝ) (out : MarketOutcome n N) :
    socialWelfare users trueCosts out =
      totalUserUtility users out + totalProverUtility trueCosts out +
        (totalUserPayments out - totalProverPayments out) := by
  simp only [socialWelfare, totalUserUtility, totalProverUtility, totalUserPayments,
    totalProverPayments, outcomeUserUtility, outcomeProverUtility, userUtility, proverUtility,
    Finset.sum_sub_distrib]
  linarith

/-- Prover profile obtained when prover `j : Fin (N + 1)` splits into `m` Sybil provers with bids
`splits : Fin m → ProverBid` (`main.tex:669-670`). The remaining `N` honest provers occupy indices
`Fin.castAdd m k` and the `m` Sybil provers occupy indices `Fin.natAdd N t`. -/
@[expose] def proverSybilProfile {N m : ℕ} (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) (splits : Fin m → ProverBid) : Fin (N + m) → ProverBid :=
  Fin.append (fun k : Fin N => provers (j.succAbove k)) splits

@[simp]
theorem proverSybilProfile_castAdd {N m : ℕ} (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) (splits : Fin m → ProverBid) (k : Fin N) :
    proverSybilProfile provers j splits (Fin.castAdd m k) = provers (j.succAbove k) := by
  simp [proverSybilProfile]

@[simp]
theorem proverSybilProfile_natAdd {N m : ℕ} (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) (splits : Fin m → ProverBid) (t : Fin m) :
    proverSybilProfile provers j splits (Fin.natAdd N t) = splits t := by
  simp [proverSybilProfile]

/-- True unit costs corresponding to `proverSybilProfile`: every Sybil split of prover `j` still
incurs prover `j`'s true unit cost `(provers j).cost`. -/
@[expose] def proverSybilTrueCosts {N m : ℕ} (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) : Fin (N + m) → ℝ :=
  Fin.append (fun k : Fin N => (provers (j.succAbove k)).cost) (fun _ : Fin m => (provers j).cost)

@[simp]
theorem proverSybilTrueCosts_castAdd {N m : ℕ} (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) (k : Fin N) :
    proverSybilTrueCosts (m := m) provers j (Fin.castAdd m k) = (provers (j.succAbove k)).cost := by
  simp [proverSybilTrueCosts]

@[simp]
theorem proverSybilTrueCosts_natAdd {N m : ℕ} (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) (t : Fin m) :
    proverSybilTrueCosts (m := m) provers j (Fin.natAdd N t) = (provers j).cost := by
  simp [proverSybilTrueCosts]

/-- Total utility earned by prover `j` across all `m` of its Sybil prover identities. -/
@[expose] def proverSybilTotalUtility {n N m : ℕ} (out : MarketOutcome n (N + m))
    (trueCost : ℝ) : ℝ :=
  ∑ t : Fin m, outcomeProverUtility out (Fin.natAdd N t) trueCost

/-- Explicit sum formula for `proverSybilTotalUtility`. -/
theorem proverSybilTotalUtility_eq_sum {n N m : ℕ} (out : MarketOutcome n (N + m))
    (trueCost : ℝ) :
    proverSybilTotalUtility out trueCost =
      ∑ t : Fin m, outcomeProverUtility out (Fin.natAdd N t) trueCost := by
  rfl

/-- User bid profile obtained when a prover appends `m` Sybil user tasks `sybils : Fin m → ℝ`
to `n` honest user bids (`main.tex:624, 636`). -/
@[expose] def userSybilProfile {n m : ℕ} (users : Fin n → ℝ) (sybils : Fin m → ℝ) :
    Fin (n + m) → ℝ :=
  Fin.append users sybils

@[simp]
theorem userSybilProfile_castAdd {n m : ℕ} (users : Fin n → ℝ) (sybils : Fin m → ℝ) (i : Fin n) :
    userSybilProfile users sybils (Fin.castAdd m i) = users i := by
  simp [userSybilProfile]

@[simp]
theorem userSybilProfile_natAdd {n m : ℕ} (users : Fin n → ℝ) (sybils : Fin m → ℝ) (t : Fin m) :
    userSybilProfile users sybils (Fin.natAdd n t) = sybils t := by
  simp [userSybilProfile]

/-- Total utility of prover `j` when submitting `m` fake (zero-valuation) Sybil user tasks:
prover `j`'s prover-side utility minus the fees paid for all of its Sybil user tasks
(`main.tex:625`). -/
@[expose] def proverWithUserSybilsUtility {n m N : ℕ} (out : MarketOutcome (n + m) N)
    (j : Fin N) (trueCost : ℝ) : ℝ :=
  outcomeProverUtility out j trueCost - ∑ t : Fin m, out.userPayment (Fin.natAdd n t)

/-- Explicit prover-utility-minus-Sybil-fees formula for `proverWithUserSybilsUtility`. -/
theorem proverWithUserSybilsUtility_eq_sub {n m N : ℕ} (out : MarketOutcome (n + m) N)
    (j : Fin N) (trueCost : ℝ) :
    proverWithUserSybilsUtility out j trueCost =
      outcomeProverUtility out j trueCost - ∑ t : Fin m, out.userPayment (Fin.natAdd n t) := by
  rfl

/-! ### Desiderata (Section 3.3, Definitions 1–8) -/

/-- **Definition 1 (Budget Balance, `def:budget-balance`, `main.tex:348-351`)**:
a mechanism is budget-balanced if the total fees collected from users are at least the total
payments to provers on every bid profile. -/
def IsBudgetBalanced (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid),
    totalProverPayments (M.run users provers) ≤ totalUserPayments (M.run users provers)

theorem isBudgetBalanced_iff {M : ZKPMarketMechanism} :
    IsBudgetBalanced M ↔
      ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid),
        totalProverPayments (M.run users provers) ≤ totalUserPayments (M.run users provers) :=
  Iff.rfl

/-- **Definition 3 (User DSIC, `def:uic`, `main.tex:362-365`)**:
for every user `i`, true valuation `v`, and arbitrary bid profile, bidding `v` truthfully
maximizes user `i`'s utility. -/
def IsUserDSIC (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (i : Fin n) (v : ℝ),
    outcomeUserUtility (M.run users provers) i v ≤
      outcomeUserUtility (M.run (Function.update users i v) provers) i v

theorem isUserDSIC_iff {M : ZKPMarketMechanism} :
    IsUserDSIC M ↔
      ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (i : Fin n) (v : ℝ),
        outcomeUserUtility (M.run users provers) i v ≤
          outcomeUserUtility (M.run (Function.update users i v) provers) i v :=
  Iff.rfl

/-- **Definition 4 (Prover DSIC, `def:pic`, `main.tex:367-370`)**:
for every prover `j` (with fixed capacity), true unit cost `c`, and arbitrary bid profile,
bidding cost `c` truthfully maximizes prover `j`'s utility. -/
def IsProverDSIC (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (j : Fin N) (c : ℝ),
    outcomeProverUtility (M.run users provers) j c ≤
      outcomeProverUtility
        (M.run users (Function.update provers j ⟨(provers j).capacity, c⟩)) j c

theorem isProverDSIC_iff {M : ZKPMarketMechanism} :
    IsProverDSIC M ↔
      ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (j : Fin N) (c : ℝ),
        outcomeProverUtility (M.run users provers) j c ≤
          outcomeProverUtility
            (M.run users (Function.update provers j ⟨(provers j).capacity, c⟩)) j c :=
  Iff.rfl

/-- **Definition 2 (Dominant Strategy Incentive Compatibility, `def:dsic`, `main.tex:357-360`)**:
a ZKP market mechanism is DSIC if it is DSIC for both users (UDSIC) and provers (PDSIC). -/
def IsDSIC (M : ZKPMarketMechanism) : Prop :=
  IsUserDSIC M ∧ IsProverDSIC M

theorem isDSIC_iff {M : ZKPMarketMechanism} :
    IsDSIC M ↔ IsUserDSIC M ∧ IsProverDSIC M :=
  Iff.rfl

/-- User individual rationality: truthful users always receive nonnegative utility. -/
def IsUserIR (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (i : Fin n),
    0 ≤ outcomeUserUtility (M.run users provers) i (users i)

theorem isUserIR_iff {M : ZKPMarketMechanism} :
    IsUserIR M ↔
      ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (i : Fin n),
        0 ≤ outcomeUserUtility (M.run users provers) i (users i) :=
  Iff.rfl

/-- Prover individual rationality: truthful provers always receive nonnegative utility. -/
def IsProverIR (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (j : Fin N),
    0 ≤ outcomeProverUtility (M.run users provers) j (provers j).cost

theorem isProverIR_iff {M : ZKPMarketMechanism} :
    IsProverIR M ↔
      ∀ {n N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid) (j : Fin N),
        0 ≤ outcomeProverUtility (M.run users provers) j (provers j).cost :=
  Iff.rfl

/-- **Definition 5 (Prover Sybil Proofness, `def:prover-sybil-proof`, `main.tex:377-380`)**:
whenever a prover `j` profits by splitting its capacity into `m` Sybil provers, no other user or
other prover experiences reduced utility. -/
def IsProverSybilProof (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N m : ℕ} (users : Fin n → ℝ) (provers : Fin (N + 1) → ProverBid)
    (j : Fin (N + 1)) (splits : Fin m → ProverBid),
    (∀ i, 0 ≤ users i) →
    (∀ k, 0 ≤ (provers k).cost) →
    (∀ t, 0 ≤ (splits t).cost) →
    (∑ t : Fin m, (splits t).capacity) = (provers j).capacity →
    let out₀ := M.run users provers
    let out₁ := M.run users (proverSybilProfile provers j splits)
    outcomeProverUtility out₀ j (provers j).cost <
        proverSybilTotalUtility out₁ (provers j).cost →
      (∀ i : Fin n,
        outcomeUserUtility out₀ i (users i) ≤ outcomeUserUtility out₁ i (users i)) ∧
      (∀ k : Fin N,
        outcomeProverUtility out₀ (j.succAbove k) (provers (j.succAbove k)).cost ≤
          outcomeProverUtility out₁ (Fin.castAdd m k) (provers (j.succAbove k)).cost)

theorem isProverSybilProof_iff {M : ZKPMarketMechanism} :
    IsProverSybilProof M ↔
      ∀ {n N m : ℕ} (users : Fin n → ℝ) (provers : Fin (N + 1) → ProverBid)
        (j : Fin (N + 1)) (splits : Fin m → ProverBid),
        (∀ i, 0 ≤ users i) →
        (∀ k, 0 ≤ (provers k).cost) →
        (∀ t, 0 ≤ (splits t).cost) →
        (∑ t : Fin m, (splits t).capacity) = (provers j).capacity →
        let out₀ := M.run users provers
        let out₁ := M.run users (proverSybilProfile provers j splits)
        outcomeProverUtility out₀ j (provers j).cost <
            proverSybilTotalUtility out₁ (provers j).cost →
          (∀ i : Fin n,
            outcomeUserUtility out₀ i (users i) ≤ outcomeUserUtility out₁ i (users i)) ∧
          (∀ k : Fin N,
            outcomeProverUtility out₀ (j.succAbove k) (provers (j.succAbove k)).cost ≤
              outcomeProverUtility out₁ (Fin.castAdd m k) (provers (j.succAbove k)).cost) :=
  Iff.rfl

/-- **Definition 6 (User Sybil Proofness, `def:user-sybil-proof`, `main.tex:382-385`)**:
whenever a prover `j` profits by submitting `m` Sybil user bids, no other user or other prover
experiences reduced utility. -/
def IsUserSybilProof (M : ZKPMarketMechanism) : Prop :=
  ∀ {n m N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid)
    (j : Fin N) (sybils : Fin m → ℝ),
    (∀ i, 0 ≤ users i) →
    (∀ k, 0 ≤ (provers k).cost) →
    (∀ t, 0 ≤ sybils t) →
    let out₀ := M.run users provers
    let out₁ := M.run (userSybilProfile users sybils) provers
    outcomeProverUtility out₀ j (provers j).cost <
        proverWithUserSybilsUtility out₁ j (provers j).cost →
      (∀ i : Fin n,
        outcomeUserUtility out₀ i (users i) ≤
          outcomeUserUtility out₁ (Fin.castAdd m i) (users i)) ∧
      (∀ k : Fin N, k ≠ j →
        outcomeProverUtility out₀ k (provers k).cost ≤
          outcomeProverUtility out₁ k (provers k).cost)

theorem isUserSybilProof_iff {M : ZKPMarketMechanism} :
    IsUserSybilProof M ↔
      ∀ {n m N : ℕ} (users : Fin n → ℝ) (provers : Fin N → ProverBid)
        (j : Fin N) (sybils : Fin m → ℝ),
        (∀ i, 0 ≤ users i) →
        (∀ k, 0 ≤ (provers k).cost) →
        (∀ t, 0 ≤ sybils t) →
        let out₀ := M.run users provers
        let out₁ := M.run (userSybilProfile users sybils) provers
        outcomeProverUtility out₀ j (provers j).cost <
            proverWithUserSybilsUtility out₁ j (provers j).cost →
          (∀ i : Fin n,
            outcomeUserUtility out₀ i (users i) ≤
              outcomeUserUtility out₁ (Fin.castAdd m i) (users i)) ∧
          (∀ k : Fin N, k ≠ j →
            outcomeProverUtility out₀ k (provers k).cost ≤
              outcomeProverUtility out₁ k (provers k).cost) :=
  Iff.rfl

/-- **Definition 7 (User Collusion Resistance, `def:user-collusion-resistance`,
`main.tex:389-392`)**: no coalition `(C_U, C_P)` of users and provers can jointly deviate to
strictly increase their combined utility while strictly lowering some non-coalition party's
utility. -/
def IsUserCollusionResistant (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N : ℕ} (users users' : Fin n → ℝ) (provers provers' : Fin N → ProverBid)
    (coalU : Finset (Fin n)) (coalP : Finset (Fin N)),
    (∀ i, 0 ≤ users i) → (∀ i, 0 ≤ users' i) →
    (∀ j, 0 ≤ (provers j).cost) → (∀ j, 0 ≤ (provers' j).cost) →
    (∀ i, i ∉ coalU → users' i = users i) →
    (∀ j, j ∉ coalP → provers' j = provers j) →
    let out₀ := M.run users provers
    let out₁ := M.run users' provers'
    (∑ i ∈ coalU, outcomeUserUtility out₀ i (users i)) +
        (∑ j ∈ coalP, outcomeProverUtility out₀ j (provers j).cost) <
      (∑ i ∈ coalU, outcomeUserUtility out₁ i (users i)) +
        (∑ j ∈ coalP, outcomeProverUtility out₁ j (provers j).cost) →
      (∀ i, i ∉ coalU →
        outcomeUserUtility out₀ i (users i) ≤ outcomeUserUtility out₁ i (users i)) ∧
      (∀ j, j ∉ coalP →
        outcomeProverUtility out₀ j (provers j).cost ≤
          outcomeProverUtility out₁ j (provers j).cost)

theorem isUserCollusionResistant_iff {M : ZKPMarketMechanism} :
    IsUserCollusionResistant M ↔
      ∀ {n N : ℕ} (users users' : Fin n → ℝ) (provers provers' : Fin N → ProverBid)
        (coalU : Finset (Fin n)) (coalP : Finset (Fin N)),
        (∀ i, 0 ≤ users i) → (∀ i, 0 ≤ users' i) →
        (∀ j, 0 ≤ (provers j).cost) → (∀ j, 0 ≤ (provers' j).cost) →
        (∀ i, i ∉ coalU → users' i = users i) →
        (∀ j, j ∉ coalP → provers' j = provers j) →
        let out₀ := M.run users provers
        let out₁ := M.run users' provers'
        (∑ i ∈ coalU, outcomeUserUtility out₀ i (users i)) +
            (∑ j ∈ coalP, outcomeProverUtility out₀ j (provers j).cost) <
          (∑ i ∈ coalU, outcomeUserUtility out₁ i (users i)) +
            (∑ j ∈ coalP, outcomeProverUtility out₁ j (provers j).cost) →
          (∀ i, i ∉ coalU →
            outcomeUserUtility out₀ i (users i) ≤ outcomeUserUtility out₁ i (users i)) ∧
          (∀ j, j ∉ coalP →
            outcomeProverUtility out₀ j (provers j).cost ≤
              outcomeProverUtility out₁ j (provers j).cost) :=
  Iff.rfl

/-- **Definition 8 (Prover Collusion Resistance, `def:prover-collusion-resistance`,
`main.tex:394-397`)**: no coalition `C_P` of provers can jointly deviate to strictly increase their
combined utility while strictly lowering some non-coalition user's or prover's utility. -/
def IsProverCollusionResistant (M : ZKPMarketMechanism) : Prop :=
  ∀ {n N : ℕ} (users : Fin n → ℝ) (provers provers' : Fin N → ProverBid)
    (coalP : Finset (Fin N)),
    (∀ i, 0 ≤ users i) →
    (∀ j, 0 ≤ (provers j).cost) → (∀ j, 0 ≤ (provers' j).cost) →
    (∀ j, j ∉ coalP → provers' j = provers j) →
    let out₀ := M.run users provers
    let out₁ := M.run users provers'
    (∑ j ∈ coalP, outcomeProverUtility out₀ j (provers j).cost) <
      (∑ j ∈ coalP, outcomeProverUtility out₁ j (provers j).cost) →
      (∀ i : Fin n,
        outcomeUserUtility out₀ i (users i) ≤ outcomeUserUtility out₁ i (users i)) ∧
      (∀ j, j ∉ coalP →
        outcomeProverUtility out₀ j (provers j).cost ≤
          outcomeProverUtility out₁ j (provers j).cost)

theorem isProverCollusionResistant_iff {M : ZKPMarketMechanism} :
    IsProverCollusionResistant M ↔
      ∀ {n N : ℕ} (users : Fin n → ℝ) (provers provers' : Fin N → ProverBid)
        (coalP : Finset (Fin N)),
        (∀ i, 0 ≤ users i) →
        (∀ j, 0 ≤ (provers j).cost) → (∀ j, 0 ≤ (provers' j).cost) →
        (∀ j, j ∉ coalP → provers' j = provers j) →
        let out₀ := M.run users provers
        let out₁ := M.run users provers'
        (∑ j ∈ coalP, outcomeProverUtility out₀ j (provers j).cost) <
          (∑ j ∈ coalP, outcomeProverUtility out₁ j (provers j).cost) →
          (∀ i : Fin n,
            outcomeUserUtility out₀ i (users i) ≤ outcomeUserUtility out₁ i (users i)) ∧
          (∀ j, j ∉ coalP →
            outcomeProverUtility out₀ j (provers j).cost ≤
              outcomeProverUtility out₁ j (provers j).cost) :=
  Iff.rfl

end Papers.arxiv_2404_06495
