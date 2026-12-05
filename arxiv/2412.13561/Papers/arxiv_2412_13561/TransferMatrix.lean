module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.Defs
public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.DYBEScalar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Single-Layer Lattice Transfer Matrix, Row/Column Equivalence, and Freezing

Constructs the single-layer column-inductive and row-inductive vertex partition functions
`singleCol`, `layerGrid`, `singleRow`, and `layerGridRow` over an arbitrary commutative ring for
any ice-rule vertex $R$-matrix family with dynamical shift $\gamma$, proves their equivalence
(`layerGrid_eq_layerGridRow`), dynamical shift conservation, column/row freezing, Case A
column expansion (`colWeight`, `singleCol_caseA_eq`), and `restrictR` color restriction.

## Main declarations

* `Papers.arxiv_2412_13561.IsIceVertex`: ice-rule vanishing predicate for vertex $R$-matrices.
* `Papers.arxiv_2412_13561.singleCol`, `Papers.arxiv_2412_13561.layerGrid`,
  `Papers.arxiv_2412_13561.singleRow`, `Papers.arxiv_2412_13561.layerGridRow`,
  `Papers.arxiv_2412_13561.layerGrid_eq_layerGridRow`: column-inductive and row-inductive
  single-layer lattice partition functions and their equivalence under the ice rule.
* `Papers.arxiv_2412_13561.singleCol_freeze_same`,
  `Papers.arxiv_2412_13561.singleRow_freeze_left`,
  `Papers.arxiv_2412_13561.singleRow_freeze_initCond`,
  `Papers.arxiv_2412_13561.colWeight`, `Papers.arxiv_2412_13561.singleCol_caseA_eq`:
  single-layer freezing and Case A column expansion.
* `Papers.arxiv_2412_13561.restrictR`, `Papers.arxiv_2412_13561.layerGrid_castSucc`:
  top-color restriction of ice-rule $R$-matrices and single-layer partition functions.
-/

public section

open scoped BigOperators
open EllipticDynamicalRMatrix

namespace Papers.arxiv_2412_13561

private theorem sum_fin_succ_equiv {K : Type*} [AddCommMonoid K] {n : ℕ} {α : Type*}
    [Fintype α] (g : (Fin (n + 1) → α) → K) :
    (∑ f : Fin (n + 1) → α, g f) = ∑ x : α, ∑ tail : Fin n → α, g (Fin.cons x tail) := by
  have heq : (∑ f : Fin (n + 1) → α, g f) = ∑ p : α × (Fin n → α), g (Fin.cons p.1 p.2) :=
    Fintype.sum_equiv (Fin.consEquiv fun _ ↦ α).symm g _ (fun f ↦ by simp)
  rw [heq, Fintype.sum_prod_type]

private theorem sum4_rearrange {K : Type*} [AddCommMonoid K] {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → K) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d := by
  simp_rw [Finset.sum_comm (s := Finset.univ (α := β)) (t := Finset.univ (α := γ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp_rw [Finset.sum_comm (s := Finset.univ (α := β)) (t := Finset.univ (α := δ))]
  exact Finset.sum_comm

private theorem sum2_mul {K : Type*} [NonUnitalNonAssocSemiring K] {α β : Type*}
    [Fintype α] [Fintype β] (f : α → K) (g : β → K) :
    (∑ a : α, ∑ b : β, f a * g b) = (∑ a : α, f a) * (∑ b : β, g b) := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private theorem init_succ_eq {n : ℕ} {α : Type*} (f : Fin (n + 2) → α) :
    (Fin.init fun c : Fin (n + 1) ↦ f c.succ) = fun c : Fin n ↦ Fin.init f c.succ :=
  funext fun c ↦ by simp [Fin.init_def]

private theorem sub_pi_single_sum_succ {K : Type*} [AddCommGroup K] {N n : ℕ} (γ : K)
    (lam : Fin N → K) (f : Fin (n + 2) → Fin N) :
    lam - Pi.single (f 0) γ - ∑ c : Fin n, (Pi.single (f c.castSucc.succ) γ : Fin N → K) =
      lam - ∑ c : Fin (n + 1), Pi.single (f c.castSucc) γ := by
  rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero, Fin.castSucc_succ]; abel

/-! ### 1. Ice-rule vertices and single-layer lattice partition functions -/

section IceRule

variable {K : Type*} [Zero K] {N : ℕ}
  {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K}

/-- Ice-rule vanishing condition: an $R$-matrix entry at row `(right, top)` and column
`(left, bottom)` vanishes unless `{right, top} = {left, bottom}` as unordered pairs. -/
def IsIceVertex (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) : Prop :=
  ∀ z w lam p q, p ≠ q → p ≠ q.swap → R z w lam p q = 0

@[simp, grind =]
theorem isIceVertex_iff (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    IsIceVertex R ↔ ∀ z w lam p q, p ≠ q → p ≠ q.swap → R z w lam p q = 0 := Iff.rfl

theorem IsIceVertex.eq_zero (hIce : IsIceVertex R) (z w : K) (lam : Fin N → K)
    {p q : Fin N × Fin N} (h1 : p ≠ q) (h2 : p ≠ q.swap) : R z w lam p q = 0 :=
  hIce z w lam p q h1 h2

private theorem IsIceVertex.zero_of (hIce : IsIceVertex R) (z w : K) (lam : Fin N → K)
    {r t l b : Fin N} (h1 : ¬(r = l ∧ t = b)) (h2 : ¬(r = b ∧ t = l)) :
    R z w lam (r, t) (l, b) = 0 :=
  hIce z w lam (r, t) (l, b) (fun h ↦ h1 (Prod.mk.inj h)) (fun h ↦ h2 (Prod.mk.inj h))

end IceRule

section SingleLayer

variable {K : Type*} [CommRing K] {N : ℕ}
  {R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K} {γ : K}

/-- Conservation of corner dynamical shifts across any nonzero ice-rule vertex. -/
theorem IsIceVertex.shift_eq (hIce : IsIceVertex R) {z w : K} {lam : Fin N → K} {r t l b : Fin N}
    (hnz : R z w lam (r, t) (l, b) ≠ 0) (γ : K) :
    (Pi.single l γ : Fin N → K) + Pi.single b γ = Pi.single r γ + Pi.single t γ := by
  by_contra hne
  exact hnz (hIce z w lam (r, t) (l, b)
    (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne rfl)
    (fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne (add_comm _ _)))

/-- Single vertical column of `K_aux` rows (`0` at top to `K_aux - 1` at bottom),
moving top-to-bottom and subtracting `Pi.single (auxIn a) γ` at each row `a`. -/
def singleCol (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) :
    ∀ {K_aux : ℕ}, (Fin K_aux → K) → K → (Fin N → K) →
    (Fin K_aux → Fin N) → Fin N → (Fin K_aux → Fin N) → Fin N → K
  | 0, _, _, _, _, bot, _, top => if bot = top then 1 else 0
  | _ + 1, z, w, lam, auxIn, bot, auxOut, top =>
    ∑ v : Fin N, R (z 0) w lam (auxOut 0, top) (auxIn 0, v) *
      singleCol R γ (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ)
        (fun a ↦ auxIn a.succ) bot (fun a ↦ auxOut a.succ) v

@[simp, grind =]
theorem singleCol_zero (z : Fin 0 → K) (w : K) (lam : Fin N → K) (auxIn : Fin 0 → Fin N)
    (bot : Fin N) (auxOut : Fin 0 → Fin N) (top : Fin N) :
    singleCol R γ z w lam auxIn bot auxOut top = if bot = top then 1 else 0 := by rw [singleCol]

theorem singleCol_succ {k : ℕ} (z : Fin (k + 1) → K) (w : K) (lam : Fin N → K)
    (auxIn : Fin (k + 1) → Fin N) (bot : Fin N) (auxOut : Fin (k + 1) → Fin N) (top : Fin N) :
    singleCol R γ z w lam auxIn bot auxOut top =
      ∑ v : Fin N, R (z 0) w lam (auxOut 0, top) (auxIn 0, v) *
        singleCol R γ (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ)
          (fun a ↦ auxIn a.succ) bot (fun a ↦ auxOut a.succ) v := by rw [singleCol]

/-- Column-inductive single-layer grid partition function over `K_aux` rows and `N_q` columns,
peeling columns left-to-right and subtracting `Pi.single (topOut c) γ` across each column `c`. -/
def layerGrid (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) :
    ∀ {K_aux N_q : ℕ}, (Fin K_aux → K) → (Fin N_q → K) → (Fin N → K) →
    (Fin K_aux → Fin N) → (Fin N_q → Fin N) → (Fin K_aux → Fin N) → (Fin N_q → Fin N) → K
  | _, 0, _, _, _, auxIn, _, auxOut, _ => if auxIn = auxOut then 1 else 0
  | _, _ + 1, z, w, lam, auxIn, botIn, auxOut, topOut =>
    ∑ mid : Fin _ → Fin N,
      singleCol R γ z (w 0) lam auxIn (botIn 0) mid (topOut 0) *
        layerGrid R γ z (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ)
          mid (fun c ↦ botIn c.succ) auxOut (fun c ↦ topOut c.succ)

@[simp, grind =]
theorem layerGrid_zero {K_aux : ℕ} (z : Fin K_aux → K) (w : Fin 0 → K) (lam : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin 0 → Fin N) (auxOut : Fin K_aux → Fin N)
    (topOut : Fin 0 → Fin N) :
    layerGrid R γ z w lam auxIn botIn auxOut topOut = if auxIn = auxOut then 1 else 0 := by
  rw [layerGrid]

theorem layerGrid_succ {K_aux n : ℕ} (z : Fin K_aux → K) (w : Fin (n + 1) → K) (lam : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin (n + 1) → Fin N) (auxOut : Fin K_aux → Fin N)
    (topOut : Fin (n + 1) → Fin N) :
    layerGrid R γ z w lam auxIn botIn auxOut topOut =
      ∑ mid : Fin K_aux → Fin N,
        singleCol R γ z (w 0) lam auxIn (botIn 0) mid (topOut 0) *
          layerGrid R γ z (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ)
            mid (fun c ↦ botIn c.succ) auxOut (fun c ↦ topOut c.succ) := by rw [layerGrid]

theorem layerGrid_snoc : ∀ {K_aux n : ℕ} (z : Fin K_aux → K) (w : Fin (n + 1) → K)
    (lam : Fin N → K) (auxIn : Fin K_aux → Fin N) (botIn : Fin (n + 1) → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin (n + 1) → Fin N),
    layerGrid R γ z w lam auxIn botIn auxOut topOut =
      ∑ mid : Fin K_aux → Fin N,
        layerGrid R γ z (Fin.init w) lam auxIn (Fin.init botIn) mid (Fin.init topOut) *
          singleCol R γ z (w (Fin.last n)) (lam - ∑ c : Fin n, Pi.single (topOut c.castSucc) γ)
            mid (botIn (Fin.last n)) auxOut (topOut (Fin.last n))
  | _, 0, z, w, lam, auxIn, botIn, auxOut, topOut => by simp [layerGrid_succ]
  | K_aux, n + 1, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ]
    simp_rw [layerGrid_snoc z (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ), Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun mid' _ ↦ ?_
    rw [layerGrid_succ, Finset.sum_mul]; refine Finset.sum_congr rfl fun mid _ ↦ ?_
    rw [sub_pi_single_sum_succ, init_succ_eq w, init_succ_eq botIn, init_succ_eq topOut]
    simp only [Fin.init_def, Fin.castSucc_zero, Fin.succ_last, mul_assoc]

/-- Single horizontal row across `N_q` columns (`0` at left to `N_q - 1` at right),
moving left-to-right and subtracting `Pi.single (top c) γ` at each column `c`. -/
def singleRow (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) :
    ∀ {N_q : ℕ}, K → (Fin N_q → K) → (Fin N → K) →
    Fin N → (Fin N_q → Fin N) → Fin N → (Fin N_q → Fin N) → K
  | 0, _, _, _, hIn, _, hOut, _ => if hIn = hOut then 1 else 0
  | _ + 1, z, w, lam, hIn, bot, hOut, top =>
    ∑ hMid : Fin N, R z (w 0) lam (hMid, top 0) (hIn, bot 0) *
      singleRow R γ z (fun c ↦ w c.succ) (lam - Pi.single (top 0) γ)
        hMid (fun c ↦ bot c.succ) hOut (fun c ↦ top c.succ)

@[simp, grind =]
theorem singleRow_zero (z : K) (w : Fin 0 → K) (lam : Fin N → K) (hIn : Fin N)
    (bot : Fin 0 → Fin N) (hOut : Fin N) (top : Fin 0 → Fin N) :
    singleRow R γ z w lam hIn bot hOut top = if hIn = hOut then 1 else 0 := by rw [singleRow]

theorem singleRow_succ {n : ℕ} (z : K) (w : Fin (n + 1) → K) (lam : Fin N → K) (hIn : Fin N)
    (bot : Fin (n + 1) → Fin N) (hOut : Fin N) (top : Fin (n + 1) → Fin N) :
    singleRow R γ z w lam hIn bot hOut top =
      ∑ hMid : Fin N, R z (w 0) lam (hMid, top 0) (hIn, bot 0) *
        singleRow R γ z (fun c ↦ w c.succ) (lam - Pi.single (top 0) γ)
          hMid (fun c ↦ bot c.succ) hOut (fun c ↦ top c.succ) := by rw [singleRow]

theorem singleRow_snoc : ∀ {n : ℕ} (z : K) (w : Fin (n + 1) → K) (lam : Fin N → K) (hIn : Fin N)
    (bot : Fin (n + 1) → Fin N) (hOut : Fin N) (top : Fin (n + 1) → Fin N),
    singleRow R γ z w lam hIn bot hOut top =
      ∑ hMid : Fin N,
        singleRow R γ z (Fin.init w) lam hIn (Fin.init bot) hMid (Fin.init top) *
          R z (w (Fin.last n)) (lam - ∑ c : Fin n, Pi.single (top c.castSucc) γ)
            (hOut, top (Fin.last n)) (hMid, bot (Fin.last n))
  | 0, z, w, lam, hIn, bot, hOut, top => by simp [singleRow_succ]
  | n + 1, z, w, lam, hIn, bot, hOut, top => by
    rw [singleRow_succ]
    simp_rw [singleRow_snoc z (fun c ↦ w c.succ) (lam - Pi.single (top 0) γ), Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun hMid' _ ↦ ?_
    rw [singleRow_succ, Finset.sum_mul]; refine Finset.sum_congr rfl fun hMid _ ↦ ?_
    rw [sub_pi_single_sum_succ, init_succ_eq w, init_succ_eq bot, init_succ_eq top]
    simp only [Fin.init_def, Fin.castSucc_zero, Fin.succ_last, mul_assoc]

/-- Row-inductive single-layer grid partition function over `K_aux` rows and `N_q` columns,
peeling rows top-to-bottom and subtracting `Pi.single (auxIn a) γ` across each row `a`. -/
def layerGridRow (R : K → K → (Fin N → K) → Matrix (Fin N × Fin N) (Fin N × Fin N) K) (γ : K) :
    ∀ {K_aux N_q : ℕ}, (Fin K_aux → K) → (Fin N_q → K) → (Fin N → K) →
    (Fin K_aux → Fin N) → (Fin N_q → Fin N) → (Fin K_aux → Fin N) → (Fin N_q → Fin N) → K
  | 0, _, _, _, _, _, botIn, _, topOut => if botIn = topOut then 1 else 0
  | _ + 1, _, z, w, lam, auxIn, botIn, auxOut, topOut =>
    ∑ vMid : Fin _ → Fin N,
      singleRow R γ (z 0) w lam (auxIn 0) vMid (auxOut 0) topOut *
        layerGridRow R γ (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ)
          (fun a ↦ auxIn a.succ) botIn (fun a ↦ auxOut a.succ) vMid

@[simp, grind =]
theorem layerGridRow_zero {N_q : ℕ} (z : Fin 0 → K) (w : Fin N_q → K) (lam : Fin N → K)
    (auxIn : Fin 0 → Fin N) (botIn : Fin N_q → Fin N) (auxOut : Fin 0 → Fin N)
    (topOut : Fin N_q → Fin N) :
    layerGridRow R γ z w lam auxIn botIn auxOut topOut = if botIn = topOut then 1 else 0 := by
  rw [layerGridRow]

theorem layerGridRow_succ {k N_q : ℕ} (z : Fin (k + 1) → K) (w : Fin N_q → K) (lam : Fin N → K)
    (auxIn : Fin (k + 1) → Fin N) (botIn : Fin N_q → Fin N) (auxOut : Fin (k + 1) → Fin N)
    (topOut : Fin N_q → Fin N) :
    layerGridRow R γ z w lam auxIn botIn auxOut topOut =
      ∑ vMid : Fin N_q → Fin N,
        singleRow R γ (z 0) w lam (auxIn 0) vMid (auxOut 0) topOut *
          layerGridRow R γ (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ)
            (fun a ↦ auxIn a.succ) botIn (fun a ↦ auxOut a.succ) vMid := by rw [layerGridRow]

theorem layerGridRow_snoc : ∀ {k N_q : ℕ} (z : Fin (k + 1) → K) (w : Fin N_q → K)
    (lam : Fin N → K) (auxIn : Fin (k + 1) → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin (k + 1) → Fin N) (topOut : Fin N_q → Fin N),
    layerGridRow R γ z w lam auxIn botIn auxOut topOut =
      ∑ vMid : Fin N_q → Fin N,
        layerGridRow R γ (Fin.init z) w lam (Fin.init auxIn) vMid (Fin.init auxOut) topOut *
          singleRow R γ (z (Fin.last k)) w (lam - ∑ a : Fin k, Pi.single (auxIn a.castSucc) γ)
            (auxIn (Fin.last k)) botIn (auxOut (Fin.last k)) vMid
  | 0, _, z, w, lam, auxIn, botIn, auxOut, topOut => by simp [layerGridRow_succ, eq_comm]
  | k + 1, N_q, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGridRow_succ]
    simp_rw [layerGridRow_snoc (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ), Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun vMid' _ ↦ ?_
    rw [layerGridRow_succ, Finset.sum_mul]; refine Finset.sum_congr rfl fun vMid _ ↦ ?_
    rw [sub_pi_single_sum_succ, init_succ_eq z, init_succ_eq auxIn, init_succ_eq auxOut]
    simp only [Fin.init_def, Fin.castSucc_zero, Fin.succ_last, mul_assoc]

private theorem layerGrid_eq_layerGridRow_aux (hIce : IsIceVertex R) :
    ∀ (K_aux N_q : ℕ) (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin N → K)
      (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
      (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N),
      layerGrid R γ z w lam auxIn botIn auxOut topOut =
        layerGridRow R γ z w lam auxIn botIn auxOut topOut
  | 0, 0, _, _, _, auxIn, botIn, auxOut, topOut => by
    simp [Subsingleton.elim auxIn auxOut, Subsingleton.elim botIn topOut]
  | 0, n + 1, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ]
    simp_rw [fun mid : Fin 0 → Fin N ↦ Subsingleton.elim mid auxIn, Fintype.sum_unique,
      singleCol_zero, layerGrid_eq_layerGridRow_aux hIce 0 n, layerGridRow_zero]
    have heq : botIn = topOut ↔
        botIn 0 = topOut 0 ∧ (fun c : Fin n ↦ botIn c.succ) = fun c : Fin n ↦ topOut c.succ :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, ht⟩ ↦ funext (Fin.cases h0 (congrFun ht))⟩
    by_cases h0 : botIn 0 = topOut 0 <;> by_cases ht :
        (fun c : Fin n ↦ botIn c.succ) = fun c : Fin n ↦ topOut c.succ <;> simp [heq, h0, ht]
  | k + 1, 0, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_zero, layerGridRow_succ]
    simp_rw [fun vMid : Fin 0 → Fin N ↦ Subsingleton.elim vMid botIn, Fintype.sum_unique,
      singleRow_zero, ← layerGrid_eq_layerGridRow_aux hIce k 0, layerGrid_zero]
    have heq : auxIn = auxOut ↔
        auxIn 0 = auxOut 0 ∧ (fun a : Fin k ↦ auxIn a.succ) = fun a : Fin k ↦ auxOut a.succ :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, ht⟩ ↦ funext (Fin.cases h0 (congrFun ht))⟩
    by_cases h0 : auxIn 0 = auxOut 0 <;> by_cases ht :
        (fun a : Fin k ↦ auxIn a.succ) = fun a : Fin k ↦ auxOut a.succ <;> simp [heq, h0, ht]
  | k + 1, n + 1, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ, sum_fin_succ_equiv]
    let A (hMid v : Fin N) (vTail : Fin n → Fin N) : K :=
      R (z 0) (w 0) lam (hMid, topOut 0) (auxIn 0, v) *
        singleRow R γ (z 0) (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ)
          hMid vTail (auxOut 0) (fun c ↦ topOut c.succ)
    let B (v : Fin N) (midTail : Fin k → Fin N) (vTail : Fin n → Fin N) : K :=
      singleCol R γ (fun a ↦ z a.succ) (w 0) (lam - Pi.single (auxIn 0) γ)
          (fun a ↦ auxIn a.succ) (botIn 0) midTail v *
        layerGrid R γ (fun a ↦ z a.succ) (fun c ↦ w c.succ)
          (lam - Pi.single (auxIn 0) γ - Pi.single v γ)
          midTail (fun c ↦ botIn c.succ) (fun a ↦ auxOut a.succ) vTail
    have step1 : ∀ hMid midTail,
        singleCol R γ z (w 0) lam auxIn (botIn 0) (Fin.cons hMid midTail) (topOut 0) *
          layerGrid R γ z (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ)
            (Fin.cons hMid midTail) (fun c ↦ botIn c.succ) auxOut (fun c ↦ topOut c.succ) =
        ∑ v : Fin N, ∑ vTail : Fin n → Fin N, A hMid v vTail * B v midTail vTail := by
      intro hMid midTail
      rw [singleCol_succ, layerGrid_eq_layerGridRow_aux hIce (k + 1) n, layerGridRow_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun vTail _ ↦ ?_; rw [← layerGrid_eq_layerGridRow_aux hIce k n]
      by_cases hnz : R (z 0) (w 0) lam (hMid, topOut 0) (auxIn 0, v) = 0
      · simp [A, hnz]
      · have hlam : lam - Pi.single (topOut 0) γ - Pi.single hMid γ =
            lam - Pi.single (auxIn 0) γ - Pi.single v γ := by
          rw [sub_sub, sub_sub, add_comm (Pi.single (topOut 0) γ : Fin N → K),
            hIce.shift_eq hnz γ]
        rw [hlam]; dsimp only [A, B]; ring
    simp_rw [step1]; rw [sum4_rearrange]
    calc
      ∑ v, ∑ vTail, ∑ hMid, ∑ midTail, A hMid v vTail * B v midTail vTail
        = ∑ v, ∑ vTail,
            singleRow R γ (z 0) w lam (auxIn 0) (Fin.cons v vTail) (auxOut 0) topOut *
            layerGridRow R γ (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ)
              (fun a ↦ auxIn a.succ) botIn (fun a ↦ auxOut a.succ) (Fin.cons v vTail) := by
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun vTail _ ↦ ?_
          rw [sum2_mul]; congr 1
          · rw [← layerGrid_eq_layerGridRow_aux hIce k (n + 1), layerGrid_succ]; rfl
      _ = layerGridRow R γ z w lam auxIn botIn auxOut topOut := by
          rw [layerGridRow_succ, sum_fin_succ_equiv]
termination_by K_aux N_q => K_aux + N_q

/-- Under the ice rule, the column-inductive grid partition function `layerGrid` equals the
row-inductive grid partition function `layerGridRow`. -/
theorem layerGrid_eq_layerGridRow (hIce : IsIceVertex R) {K_aux N_q : ℕ} (z : Fin K_aux → K)
    (w : Fin N_q → K) (lam : Fin N → K) (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N) :
    layerGrid R γ z w lam auxIn botIn auxOut topOut =
      layerGridRow R γ z w lam auxIn botIn auxOut topOut :=
  layerGrid_eq_layerGridRow_aux hIce K_aux N_q z w lam auxIn botIn auxOut topOut

theorem singleRow_shift_conservation (hIce : IsIceVertex R) :
    ∀ {N_q : ℕ} (z : K) (w : Fin N_q → K) (lam : Fin N → K) (hIn : Fin N) (bot : Fin N_q → Fin N)
    (hOut : Fin N) (top : Fin N_q → Fin N), singleRow R γ z w lam hIn bot hOut top ≠ 0 →
      (Pi.single hIn γ : Fin N → K) + ∑ c : Fin N_q, Pi.single (bot c) γ =
        Pi.single hOut γ + ∑ c : Fin N_q, Pi.single (top c) γ
  | 0, _, _, _, hIn, _, hOut, _, hnz => by
    by_cases h : hIn = hOut
    · subst h; simp
    · simp [h] at hnz
  | n + 1, z, w, lam, hIn, bot, hOut, top, hnz => by
    rw [singleRow_succ] at hnz
    obtain ⟨hMid, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have h1 := hIce.shift_eq (left_ne_zero_of_mul ht) γ
    have h2 := singleRow_shift_conservation hIce z (fun c ↦ w c.succ)
      (lam - Pi.single (top 0) γ) hMid (fun c ↦ bot c.succ) hOut (fun c ↦ top c.succ)
      (right_ne_zero_of_mul ht)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    refine add_right_cancel (b := (Pi.single hMid γ : Fin N → K)) ?_
    calc
      _ = (Pi.single hIn γ + Pi.single (bot 0) γ) +
          (Pi.single hMid γ + ∑ c : Fin n, Pi.single (bot c.succ) γ) := by abel
      _ = Pi.single (top 0) γ + Pi.single hMid γ +
          (Pi.single hOut γ + ∑ c : Fin n, Pi.single (top c.succ) γ) := by rw [h1, h2]; abel
      _ = _ := by abel

theorem layerGridRow_shift_conservation (hIce : IsIceVertex R) :
    ∀ {K_aux N_q : ℕ} (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N) (auxOut : Fin K_aux → Fin N)
    (topOut : Fin N_q → Fin N), layerGridRow R γ z w lam auxIn botIn auxOut topOut ≠ 0 →
      (∑ a : Fin K_aux, (Pi.single (auxIn a) γ : Fin N → K)) +
        ∑ c : Fin N_q, Pi.single (botIn c) γ =
      (∑ a : Fin K_aux, Pi.single (auxOut a) γ) + ∑ c : Fin N_q, Pi.single (topOut c) γ
  | 0, _, _, _, _, _, botIn, _, topOut, hnz => by
    rw [layerGridRow_zero] at hnz
    by_cases h : botIn = topOut
    · subst h; simp
    · simp [h] at hnz
  | k + 1, _, z, w, lam, auxIn, botIn, auxOut, topOut, hnz => by
    rw [layerGridRow_succ] at hnz
    obtain ⟨vMid, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have h1 := singleRow_shift_conservation hIce (z 0) w lam (auxIn 0) vMid (auxOut 0) topOut
      (left_ne_zero_of_mul ht)
    have h2 := layerGridRow_shift_conservation hIce (fun a ↦ z a.succ) w
      (lam - Pi.single (auxIn 0) γ) (fun a ↦ auxIn a.succ) botIn (fun a ↦ auxOut a.succ) vMid
      (right_ne_zero_of_mul ht)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    refine add_right_cancel (b := ∑ c, (Pi.single (vMid c) γ : Fin N → K)) ?_
    calc
      _ = (Pi.single (auxIn 0) γ + ∑ c, Pi.single (vMid c) γ) +
          ((∑ a : Fin k, Pi.single (auxIn a.succ) γ) + ∑ c, Pi.single (botIn c) γ) := by abel
      _ = (Pi.single (auxOut 0) γ + ∑ c, Pi.single (topOut c) γ) +
          ((∑ a : Fin k, Pi.single (auxOut a.succ) γ) + ∑ c, Pi.single (vMid c) γ) := by
          rw [h1, h2]
      _ = _ := by abel

theorem singleCol_freeze_same (hIce : IsIceVertex R) :
    ∀ {K_aux : ℕ} (z : Fin K_aux → K) (w : K) (lam : Fin N → K) (auxIn : Fin K_aux → Fin N)
    (c : Fin N), singleCol R γ z w lam auxIn c (fun _ ↦ c) c =
      (if auxIn = fun _ ↦ c then 1 else 0) *
        ∏ a : Fin K_aux, R (z a) w (lam - a.1 • Pi.single c γ) (c, c) (c, c)
  | 0, _, _, _, auxIn, c => by simp [Subsingleton.elim auxIn (fun _ ↦ c)]
  | k + 1, z, w, lam, auxIn, c => by
    rw [singleCol_succ]
    by_cases h0 : auxIn 0 = c
    · rw [Finset.sum_eq_single c (fun v _ hv ↦ by
          rw [hIce.zero_of _ _ _ (fun h ↦ hv h.2.symm) (fun h ↦ hv h.1.symm), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ c) h), h0, singleCol_freeze_same hIce,
        Fin.prod_univ_succ]
      have hlam : ∀ a : Fin k, lam - Pi.single c γ - a.1 • (Pi.single c γ : Fin N → K) =
          lam - (a.1 + 1) • Pi.single c γ := fun a ↦ by rw [sub_sub, succ_nsmul']
      have hiff : auxIn = (fun _ ↦ c) ↔ (fun a : Fin k ↦ auxIn a.succ) = fun _ ↦ c :=
        ⟨fun h ↦ funext fun a ↦ congrFun h a.succ, fun h ↦ funext (Fin.cases h0 (congrFun h))⟩
      simp only [Fin.val_zero, zero_smul, sub_zero, Fin.val_succ, hlam, hiff]
      split_ifs <;> ring
    · rw [Finset.sum_eq_zero fun v _ ↦ by
          rw [hIce.zero_of _ _ _ (fun h ↦ h0 h.1.symm) (fun h ↦ h0 h.2.symm), zero_mul],
        ite_eq_right (fun h ↦ h0 (congrFun h 0)), zero_mul]

theorem singleRow_freeze_left (hIce : IsIceVertex R) {c M1 : Fin N} (hc : c ≠ M1) :
    ∀ {N_q : ℕ} (z : K) (w : Fin N_q → K) (lam : Fin N → K) (hIn : Fin N) (top : Fin N_q → Fin N),
    singleRow R γ z w lam hIn (fun _ ↦ M1) c top =
      (if hIn = c ∧ top = fun _ ↦ M1 then 1 else 0) *
        ∏ j : Fin N_q, R z (w j) (lam - j.1 • Pi.single M1 γ) (c, M1) (c, M1)
  | 0, _, _, _, hIn, top => by simp [Subsingleton.elim top (fun _ ↦ M1)]
  | n + 1, z, w, lam, hIn, top => by
    rw [singleRow_snoc]
    by_cases ht : top (Fin.last n) = M1
    · rw [Finset.sum_eq_single c (fun hMid _ hne ↦ by
          rw [hIce.zero_of _ _ _ (fun h ↦ hne h.1.symm) (fun h ↦ hc h.1), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ c) h)]
      simp only [ht, Fin.init_def]
      change singleRow R γ z (Fin.init w) lam hIn (fun _ ↦ M1) c (Fin.init top) * _ = _
      rw [singleRow_freeze_left hIce hc, Fin.prod_univ_castSucc]
      have htop_iff : (top = fun _ ↦ M1) ↔ (Fin.init top = fun _ ↦ M1) :=
        ⟨fun h ↦ funext fun j ↦ by simp [Fin.init_def, h],
          fun h ↦ funext (Fin.lastCases ht (fun j ↦ by simpa [Fin.init_def] using congrFun h j))⟩
      by_cases hcond : hIn = c ∧ Fin.init top = fun _ ↦ M1
      · simp only [hcond, and_self, ↓reduceIte, htop_iff.mpr hcond.2, Finset.sum_const,
          Finset.card_fin, one_mul, Fin.val_castSucc, Fin.val_last, Fin.init_def]
      · simp [htop_iff, hcond]
    · rw [Finset.sum_eq_zero fun hMid _ ↦ by
          rw [hIce.zero_of _ _ _ (fun h ↦ ht h.2) (fun h ↦ hc h.1), mul_zero],
        ite_eq_right (fun h ↦ ht (congrFun h.2 (Fin.last n))), zero_mul]

theorem singleRow_freeze_initCond (hIce : IsIceVertex R) {c M1 : Fin N} (hc : c ≠ M1) {L' : ℕ}
    (z : K) (w : Fin (L' + 1) → K) (lam : Fin N → K) (hIn : Fin N) (top : Fin (L' + 1) → Fin N)
    (htop_init : ∀ j : Fin L', top j.castSucc = M1) (htop_last : top (Fin.last L') = c) :
    singleRow R γ z w lam hIn (fun _ ↦ M1) M1 top =
      (if hIn = c then 1 else 0) *
        (∏ j : Fin L', R z (w j.castSucc) (lam - j.1 • Pi.single M1 γ) (c, M1) (c, M1)) *
        R z (w (Fin.last L')) (lam - L' • Pi.single M1 γ) (M1, c) (c, M1) := by
  rw [singleRow_snoc, htop_last]
  have hinit : Fin.init top = fun _ : Fin L' ↦ M1 := funext htop_init
  rw [Finset.sum_eq_single c (fun hMid _ hne ↦ by
      rw [hIce.zero_of _ _ _ (fun h ↦ hc h.2) (fun h ↦ hne h.2.symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ c) h)]
  simp only [hinit, Fin.init_def, htop_init, Finset.sum_const, Finset.card_fin]
  change singleRow R γ z (Fin.init w) lam hIn (fun _ ↦ M1) c (fun _ ↦ M1) * _ = _
  rw [singleRow_freeze_left hIce hc]; simp [Fin.init_def]

end SingleLayer

section SuccLayer

variable {K : Type*} [CommRing K] {N' : ℕ}
  {R : K → K → (Fin (N' + 1) → K) →
    Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K} {γ : K}

/-- Single-row factor product in Case A column expansion when the unique horizontal `c` exit
occurs at row `l : Fin k_M`. -/
def colWeight (R : K → K → (Fin (N' + 1) → K) →
      Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K)
    (γ : K) {k_M : ℕ} (z : Fin k_M → K) (w : K) (Λ : Fin (N' + 1) → K) (c : Fin (N' + 1))
    (l : Fin k_M) : K :=
  let M1 := Fin.last N'
  ∏ a : Fin k_M,
    if a < l then R (z a) w (Λ - a.1 • Pi.single M1 γ) (M1, c) (M1, c)
    else if a = l then R (z l) w (Λ - l.1 • Pi.single M1 γ) (M1, c) (c, M1)
    else R (z a) w (Λ - (a.1 - 1) • Pi.single M1 γ - Pi.single c γ) (M1, M1) (M1, M1)

theorem colWeight_def {k_M : ℕ} (z : Fin k_M → K) (w : K) (Λ : Fin (N' + 1) → K)
    (c : Fin (N' + 1)) (l : Fin k_M) :
    let M1 := Fin.last N'
    colWeight R γ z w Λ c l = ∏ a : Fin k_M,
      if a < l then R (z a) w (Λ - a.1 • Pi.single M1 γ) (M1, c) (M1, c)
      else if a = l then R (z l) w (Λ - l.1 • Pi.single M1 γ) (M1, c) (c, M1)
      else R (z a) w (Λ - (a.1 - 1) • Pi.single M1 γ - Pi.single c γ) (M1, M1) (M1, M1) := by rfl

theorem singleCol_caseA_eq (hIce : IsIceVertex R) {c : Fin (N' + 1)} (hc : c ≠ Fin.last N') :
    ∀ {k_M : ℕ} (z : Fin k_M → K) (w : K) (Λ : Fin (N' + 1) → K)
    (auxIn : Fin k_M → Fin (N' + 1)),
    singleCol R γ z w Λ auxIn (Fin.last N') (fun _ ↦ Fin.last N') c =
      ∑ l : Fin k_M, (if auxIn = (fun a ↦ if a = l then c else Fin.last N') then 1 else 0) *
        colWeight R γ z w Λ c l
  | 0, _, _, _, auxIn => by simp [hc.symm]
  | k + 1, z, w, Λ, auxIn => by
    let M1 : Fin (N' + 1) := Fin.last N'
    rw [singleCol_succ]
    by_cases h0c : auxIn 0 = c
    · rw [Finset.sum_eq_single M1 (fun v _ hv ↦ by
          rw [hIce.zero_of _ _ _ (fun h ↦ hc (h0c ▸ h.1.symm)) (fun h ↦ hv h.1.symm), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ M1) h), h0c, singleCol_freeze_same hIce,
        Fin.sum_univ_succ]
      have htail0 : ∀ l : Fin k, auxIn ≠ fun a : Fin (k + 1) ↦ if a = l.succ then c else M1 :=
        fun l h ↦ hc (by
          have h0 := congrFun h 0
          have hne : (0 : Fin (k + 1)) ≠ l.succ := (Fin.succ_ne_zero l).symm
          rwa [h0c, ite_eq_right hne] at h0)
      have heq0 : (auxIn = fun a : Fin (k + 1) ↦ if a = 0 then c else M1) ↔
          (fun a : Fin k ↦ auxIn a.succ) = fun _ ↦ M1 :=
        ⟨fun h ↦ funext fun a ↦ by simpa using congrFun h a.succ,
          fun h ↦ funext (Fin.cases (by simpa using h0c) (fun a ↦ by simpa using congrFun h a))⟩
      have hcol0 : colWeight R γ z w Λ c 0 = R (z 0) w Λ (M1, c) (c, M1) *
          ∏ a : Fin k, R (z a.succ) w (Λ - Pi.single c γ - a.1 • Pi.single M1 γ)
            (M1, M1) (M1, M1) := by
        rw [colWeight_def, Fin.prod_univ_succ]
        simp only [Fin.val_zero, zero_smul, sub_zero, lt_self_iff_false, ↓reduceIte,
          Fin.succ_ne_zero, Fin.not_lt_zero, Fin.val_succ, Nat.add_sub_cancel]
        exact congrArg _ (Finset.prod_congr rfl fun a _ ↦ by
          dsimp only [M1]; rw [sub_sub, add_comm (a.1 • _), ← sub_sub])
      have hsum0 : (∑ i : Fin k,
          (if auxIn = fun a ↦ if a = i.succ then c else M1 then (1 : K) else 0) *
            colWeight R γ z w Λ c i.succ) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [ite_eq_right (htail0 l), zero_mul]
      dsimp only [M1] at heq0 hcol0 hsum0 ⊢
      rw [hsum0, add_zero, hcol0]
      by_cases hcond : auxIn = fun a : Fin (k + 1) ↦ if a = 0 then c else Fin.last N'
      · rw [ite_eq_left hcond, ite_eq_left (heq0.mp hcond), one_mul, one_mul]
      · rw [ite_eq_right hcond, ite_eq_right (mt heq0.mpr hcond), zero_mul, zero_mul, mul_zero]
    · by_cases h0m : auxIn 0 = M1
      · rw [Finset.sum_eq_single c (fun v _ hv ↦ by
            rw [hIce.zero_of _ _ _ (fun h ↦ hv h.2.symm) (fun h ↦ h0c h.2.symm), zero_mul])
            (fun h ↦ absurd (Finset.mem_univ c) h), h0m, singleCol_caseA_eq hIce hc,
          Fin.sum_univ_succ]
        have hne0 : auxIn ≠ fun a : Fin (k + 1) ↦ if a = 0 then c else M1 :=
          fun h ↦ h0c (by simpa using congrFun h 0)
        dsimp only [M1] at h0m hne0 ⊢
        rw [ite_eq_right hne0, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have heql : ((fun a : Fin k ↦ auxIn a.succ) = fun a ↦ if a = l then c else Fin.last N') ↔
            (auxIn = fun a : Fin (k + 1) ↦ if a = l.succ then c else Fin.last N') :=
          ⟨fun h ↦ funext (Fin.cases (by simp [h0m, (Fin.succ_ne_zero l).symm])
              (fun a ↦ by simpa [Fin.succ_inj] using congrFun h a)),
            fun h ↦ funext fun a ↦ by simpa [Fin.succ_inj] using congrFun h a.succ⟩
        have hcoll : colWeight R γ z w Λ c l.succ = R (z 0) w Λ (Fin.last N', c) (Fin.last N', c) *
            colWeight R γ (fun a ↦ z a.succ) w (Λ - Pi.single (Fin.last N') γ) c l := by
          rw [colWeight_def, colWeight_def, Fin.prod_univ_succ]
          simp only [Fin.val_zero, zero_smul, sub_zero, Fin.succ_pos, ↓reduceIte,
            Fin.succ_lt_succ_iff, Fin.succ_inj, Fin.val_succ]
          refine congrArg _ (Finset.prod_congr rfl fun a _ ↦ ?_)
          split_ifs with h1 h2
          · rw [succ_nsmul', ← sub_sub]
          · rw [succ_nsmul', ← sub_sub]
          · have ha : 1 ≤ a.1 := Nat.pos_of_ne_zero fun h ↦ h1 (Fin.lt_def.mpr (by omega))
            have hs : (a.1 - 1 + 1) • (Pi.single (Fin.last N') γ : Fin (N' + 1) → K) =
                a.1 • Pi.single (Fin.last N') γ := by rw [Nat.sub_add_cancel ha]
            rw [Nat.add_sub_cancel, ← hs, succ_nsmul', ← sub_sub]
        rw [hcoll]
        by_cases hcond : auxIn = fun a : Fin (k + 1) ↦ if a = l.succ then c else Fin.last N'
        · rw [ite_eq_left hcond, ite_eq_left (heql.mpr hcond), one_mul, one_mul]
        · rw [ite_eq_right hcond, ite_eq_right (mt heql.mp hcond), zero_mul, zero_mul, mul_zero]
      · rw [Finset.sum_eq_zero fun v _ ↦ by
            rw [hIce.zero_of _ _ _ (fun h ↦ h0m h.1.symm) (fun h ↦ h0c h.2.symm), zero_mul]]
        symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hne : auxIn ≠ fun a : Fin (k + 1) ↦ if a = l then c else M1 := fun h ↦ by
          have := congrFun h 0; split_ifs at this <;> contradiction
        rw [ite_eq_right hne, zero_mul]

/-- Restriction of a `(N' + 1)`-color $R$-matrix to colors `Fin.castSucc : Fin N' → Fin (N' + 1)`,
fixing the `(N' + 1)`-st dynamical parameter component to `lamTop`. -/
def restrictR (lamTop : K)
    (R : K → K → (Fin (N' + 1) → K) →
      Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K) :
    K → K → (Fin N' → K) → Matrix (Fin N' × Fin N') (Fin N' × Fin N') K :=
  fun z w lam ↦ Matrix.of fun p q ↦
    R z w (Fin.snoc lam lamTop) (p.1.castSucc, p.2.castSucc) (q.1.castSucc, q.2.castSucc)

omit [CommRing K] in
theorem restrictR_def (lamTop : K) (R : K → K → (Fin (N' + 1) → K) →
      Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K) :
    restrictR lamTop R = fun z w lam ↦ Matrix.of fun p q ↦
      R z w (Fin.snoc lam lamTop) (p.1.castSucc, p.2.castSucc) (q.1.castSucc, q.2.castSucc) := by
  rfl

omit [CommRing K] in
@[simp, grind =]
theorem restrictR_apply (lamTop : K) (R : K → K → (Fin (N' + 1) → K) →
      Matrix (Fin (N' + 1) × Fin (N' + 1)) (Fin (N' + 1) × Fin (N' + 1)) K)
    (z w : K) (lam : Fin N' → K) (p q : Fin N' × Fin N') :
    restrictR lamTop R z w lam p q =
      R z w (Fin.snoc lam lamTop) (p.1.castSucc, p.2.castSucc) (q.1.castSucc, q.2.castSucc) := by
  rfl

theorem IsIceVertex.restrictR (lamTop : K) (hIce : IsIceVertex R) :
    IsIceVertex (restrictR lamTop R) := fun _ _ _ _ _ h1 h2 ↦
  hIce.zero_of _ _ _
    (fun h ↦ h1 (Prod.ext (Fin.castSucc_injective N' h.1) (Fin.castSucc_injective N' h.2)))
    (fun h ↦ h2 (Prod.ext (Fin.castSucc_injective N' h.1) (Fin.castSucc_injective N' h.2)))

private theorem snoc_sub_pi_single_castSucc (lam : Fin N' → K) (lamTop : K) (c : Fin N') (γ : K) :
    Fin.snoc lam lamTop - (Pi.single c.castSucc γ : Fin (N' + 1) → K) =
      Fin.snoc (lam - Pi.single c γ) lamTop := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, Pi.single_apply,
    Fin.castSucc_inj]) i

private theorem sum_fin_succ_ne_last {k : ℕ} (g : (Fin k → Fin (N' + 1)) → K)
    (hg : ∀ f, (∃ a, f a = Fin.last N') → g f = 0) :
    (∑ f : Fin k → Fin (N' + 1), g f) = ∑ f' : Fin k → Fin N', g (Fin.castSucc ∘ f') := by
  let S := Finset.univ.image fun f' : Fin k → Fin N' ↦ Fin.castSucc ∘ f'
  have hinj : Function.Injective (fun f' : Fin k → Fin N' ↦ Fin.castSucc ∘ f') := fun _ _ h ↦
    funext fun a ↦ Fin.castSucc_injective N' (congrFun h a)
  rw [← Finset.sum_subset (Finset.subset_univ S) ?_, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  intro f _ hf; apply hg; by_contra hno; push Not at hno; apply hf; rw [Finset.mem_image]
  exact ⟨fun a ↦ ⟨(f a).1, Fin.val_lt_last (hno a)⟩, Finset.mem_univ _, funext fun a ↦ by ext; rfl⟩

theorem singleCol_ne_last (hIce : IsIceVertex R) :
    ∀ {K_aux : ℕ} (z : Fin K_aux → K) (w : K) (lam : Fin (N' + 1) → K)
    (auxIn : Fin K_aux → Fin (N' + 1)) (bot : Fin (N' + 1)) (auxOut : Fin K_aux → Fin (N' + 1))
    (top : Fin (N' + 1)), (∀ a, auxOut a ≠ Fin.last N') → top ≠ Fin.last N' →
    singleCol R γ z w lam auxIn bot auxOut top ≠ 0 →
      (∀ a, auxIn a ≠ Fin.last N') ∧ bot ≠ Fin.last N'
  | 0, _, _, _, _, bot, _, top, _, htop, hnz => by
    rw [singleCol_zero] at hnz
    by_cases h : bot = top
    · exact ⟨fun a ↦ Fin.elim0 a, h ▸ htop⟩
    · simp [h] at hnz
  | k + 1, z, w, lam, auxIn, bot, auxOut, top, hout, htop, hnz => by
    rw [singleCol_succ] at hnz
    obtain ⟨v, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hne : auxIn 0 ≠ Fin.last N' ∧ v ≠ Fin.last N' := by
      have ha : auxOut 0 ≠ Fin.last N' := hout 0; by_contra hnot
      exact left_ne_zero_of_mul ht (hIce.zero_of _ _ _
        (fun h ↦ hnot ⟨h.1 ▸ ha, h.2 ▸ htop⟩) (fun h ↦ hnot ⟨h.2 ▸ htop, h.1 ▸ ha⟩))
    have ih := singleCol_ne_last hIce (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ)
      (fun a ↦ auxIn a.succ) bot (fun a ↦ auxOut a.succ) v (fun a ↦ hout a.succ) hne.2
      (right_ne_zero_of_mul ht)
    exact ⟨Fin.cases hne.1 ih.1, ih.2⟩

theorem layerGrid_ne_last (hIce : IsIceVertex R) :
    ∀ {K_aux N_q : ℕ} (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin (N' + 1) → K)
    (auxIn : Fin K_aux → Fin (N' + 1)) (botIn : Fin N_q → Fin (N' + 1))
    (auxOut : Fin K_aux → Fin (N' + 1)) (topOut : Fin N_q → Fin (N' + 1)),
    (∀ a, auxOut a ≠ Fin.last N') → (∀ c, topOut c ≠ Fin.last N') →
    layerGrid R γ z w lam auxIn botIn auxOut topOut ≠ 0 →
      (∀ a, auxIn a ≠ Fin.last N') ∧ (∀ c, botIn c ≠ Fin.last N')
  | _, 0, _, _, _, auxIn, _, auxOut, _, hout, _, hnz => by
    rw [layerGrid_zero] at hnz
    by_cases h : auxIn = auxOut
    · exact ⟨h ▸ hout, fun c ↦ Fin.elim0 c⟩
    · simp [h] at hnz
  | K_aux, n + 1, z, w, lam, auxIn, botIn, auxOut, topOut, hout, htop, hnz => by
    rw [layerGrid_succ] at hnz
    obtain ⟨mid, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have ih := layerGrid_ne_last hIce z (fun c ↦ w c.succ) (lam - Pi.single (topOut 0) γ)
      mid (fun c ↦ botIn c.succ) auxOut (fun c ↦ topOut c.succ) hout (fun c ↦ htop c.succ)
      (right_ne_zero_of_mul ht)
    have hcol := singleCol_ne_last hIce z (w 0) lam auxIn (botIn 0) mid (topOut 0)
      ih.1 (htop 0) (left_ne_zero_of_mul ht)
    exact ⟨hcol.1, Fin.cases hcol.2 ih.2⟩

theorem singleCol_castSucc (lamTop : K) (hIce : IsIceVertex R) :
    ∀ {K_aux : ℕ} (z : Fin K_aux → K) (w : K) (lam : Fin N' → K) (auxIn : Fin K_aux → Fin N')
    (bot : Fin N') (auxOut : Fin K_aux → Fin N') (top : Fin N'),
    singleCol R γ z w (Fin.snoc lam lamTop) (Fin.castSucc ∘ auxIn) bot.castSucc
        (Fin.castSucc ∘ auxOut) top.castSucc =
      singleCol (restrictR lamTop R) γ z w lam auxIn bot auxOut top
  | 0, _, _, _, _, bot, _, top => by simp [Fin.castSucc_inj]
  | k + 1, z, w, lam, auxIn, bot, auxOut, top => by
    rw [singleCol_succ, singleCol_succ]; simp only [Function.comp_apply]
    have hlast : R (z 0) w (Fin.snoc lam lamTop) ((auxOut 0).castSucc, top.castSucc)
        ((auxIn 0).castSucc, Fin.last N') = 0 :=
      hIce.zero_of _ _ _ (fun h ↦ (Fin.castSucc_lt_last top).ne h.2)
        (fun h ↦ (Fin.castSucc_lt_last (auxOut 0)).ne h.1)
    rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun v' _ ↦ ?_
    have ih := singleCol_castSucc lamTop hIce (fun a ↦ z a.succ) w (lam - Pi.single (auxIn 0) γ)
      (fun a ↦ auxIn a.succ) bot (fun a ↦ auxOut a.succ) v'
    dsimp only [Function.comp_def] at ih
    rw [snoc_sub_pi_single_castSucc, ih, restrictR_apply]

theorem layerGrid_castSucc (lamTop : K) (hIce : IsIceVertex R) :
    ∀ {K_aux N_q : ℕ} (z : Fin K_aux → K) (w : Fin N_q → K) (lam : Fin N' → K)
    (auxIn : Fin K_aux → Fin N') (botIn : Fin N_q → Fin N') (auxOut : Fin K_aux → Fin N')
    (topOut : Fin N_q → Fin N'),
    layerGrid R γ z w (Fin.snoc lam lamTop) (Fin.castSucc ∘ auxIn) (Fin.castSucc ∘ botIn)
        (Fin.castSucc ∘ auxOut) (Fin.castSucc ∘ topOut) =
      layerGrid (restrictR lamTop R) γ z w lam auxIn botIn auxOut topOut
  | _, 0, _, _, _, auxIn, _, auxOut, _ => by
    have hinj : (Fin.castSucc ∘ auxIn = Fin.castSucc ∘ auxOut) ↔ auxIn = auxOut :=
      ⟨fun h ↦ funext fun a ↦ Fin.castSucc_injective N' (congrFun h a), fun h ↦ h ▸ rfl⟩
    simp [hinj]
  | K_aux, n + 1, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ, layerGrid_succ, sum_fin_succ_ne_last (k := K_aux) _ ?_]
    · refine Finset.sum_congr rfl fun mid' _ ↦ ?_
      change singleCol R γ z (w 0) (Fin.snoc lam lamTop) (Fin.castSucc ∘ auxIn) (botIn 0).castSucc
          (Fin.castSucc ∘ mid') (topOut 0).castSucc *
        layerGrid R γ z (fun c ↦ w c.succ) (Fin.snoc lam lamTop - Pi.single (topOut 0).castSucc γ)
          (Fin.castSucc ∘ mid') (Fin.castSucc ∘ fun c ↦ botIn c.succ) (Fin.castSucc ∘ auxOut)
          (Fin.castSucc ∘ fun c ↦ topOut c.succ) = _
      rw [singleCol_castSucc lamTop hIce, snoc_sub_pi_single_castSucc,
        layerGrid_castSucc lamTop hIce]
    · rintro mid ⟨a, ha⟩
      have h0 : layerGrid R γ z (fun c ↦ w c.succ)
          (Fin.snoc lam lamTop - Pi.single (topOut 0).castSucc γ) mid
          (fun c ↦ (botIn c.succ).castSucc) (Fin.castSucc ∘ auxOut)
          (fun c ↦ (topOut c.succ).castSucc) = 0 := by
        by_contra hnz
        exact (layerGrid_ne_last hIce _ _ _ _ _ _ _
          (fun x ↦ (Fin.castSucc_lt_last (auxOut x)).ne)
          (fun c ↦ (Fin.castSucc_lt_last (topOut c.succ)).ne) hnz).1 a ha
      simp only [Function.comp_apply, h0, mul_zero]

end SuccLayer

end Papers.arxiv_2412_13561

