module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Weber, "Link patterns and elliptic
   Hecke algebra", arXiv:2404.08911, https://arxiv.org/abs/2404.08911, DOI:
   https://doi.org/10.1112/jlms.70648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08911.SchubertVarieties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elliptic Weight Functions, Boundary Divisor Multiplicities, and Elliptic Witnesses

Formalizes Sections 19 and 20 of Andrzej Weber, *Link patterns and elliptic Hecke algebra*
(`arXiv:2404.08911`):
1. Section 19: the `m = 2n - 1, r = n - 1` elliptic weight quotient `ellWeightQuot`, algebraic
   cancellation identity `ellWeightQuot_one_eq`, fixed-point specialization
   `ellWeightSimplified_restrict` (`euEllFl` at `id`, `0` at `σ ≠ id`), Corollary `RTVsubs`
   (`ellWeightQuot_rMatrix_step` and `ellWeight_eq_ellWeightQuot` under `μ_i ↦ h + μ_n - μ_i`),
   Example `n = 3, m = 5, r = 2` (`example_weight_n3`), and the compiling counterexample
   `paper_borelWeight_index_false` for the reversed index order in `B'` at `main.tex:1694`.
2. Section 20: boundary-divisor multiplicity formula `boundaryMult`
   (`α_1 = 1 + k + s λ_a + t λ_b - s - t`), general word-level multiplicity correspondence
   `wordParams_eq_one_sub_boundaryMults`, and Example `m = 3, r = 1`
   (`example_31_pattern_and_resolution`, `example_31_boundary_mults`).
3. Concrete `n = 3` non-vacuity elliptic witness `schubert_weight_normTheta_I_n3` on
   `normTheta UpperHalfPlane.I`.

All theorems are proved under standard Lean axioms.
-/

public section

open Complex EllipticDynamicalRMatrix TauCeti TauCeti.BraidGroup
open scoped Real BigOperators Matrix

namespace Papers.arxiv_2404_08911

/-! ### 1. Section 19: Elliptic Weight Function (`m = 2n - 1, r = n - 1`) -/

section EllipticWeightFunction

variable {K : Type*}

/-- Pack `z : Fin n → K` and `γ : Fin (n - 1) → K` into `Fin (2 * n - 1) → K`
(`x_i = z_i` for `i < n`, `x_{j+n} = γ_j` for `j < n - 1`, Section 19, `main.tex:1689`). -/
def zγVec {n : ℕ} (z : Fin n → K) (γ : Fin (n - 1) → K) (i : Fin (2 * n - 1)) : K :=
  if hi : i.1 < n then z ⟨i.1, hi⟩ else γ ⟨i.1 - n, by omega⟩

private theorem zγVec_of_lt {n : ℕ} (z : Fin n → K) (γ : Fin (n - 1) → K)
    (i : Fin (2 * n - 1)) (hi : i.1 < n) : zγVec z γ i = z ⟨i.1, hi⟩ := by
  simp [zγVec, hi]

private theorem zγVec_of_ge {n : ℕ} (z : Fin n → K) (γ : Fin (n - 1) → K)
    (i : Fin (2 * n - 1)) (hi : n ≤ i.1) : zγVec z γ i = γ ⟨i.1 - n, by omega⟩ := by
  simp [zγVec, Nat.not_lt.mpr hi]

theorem zγVec_comp_embedTopPerm {n : ℕ} (hn : 1 ≤ n) (z : Fin n → K) (γ : Fin (n - 1) → K)
    (w : Equiv.Perm (Fin n)) :
    zγVec z γ ∘ embedTopPerm (by omega : n ≤ 2 * n - 1) w = zγVec (z ∘ w) γ := by
  funext i
  by_cases hi : i.1 < n
  · rw [Function.comp_apply, embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n - 1) w i hi,
      zγVec_of_lt z γ _ (w ⟨i.1, hi⟩).2, zγVec_of_lt (z ∘ w) γ i hi, Function.comp_apply]
  · have hge : n ≤ i.1 := Nat.le_of_not_lt hi
    rw [Function.comp_apply, embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n - 1) w i hge,
      zγVec_of_ge z γ i hge, zγVec_of_ge (z ∘ w) γ i hge]

variable [Field K]

/-- RTV parameter substitution `μ_i := h + μ_n - μ_i` (`1 ≤ i < n`, additive form of
`μ_i := h μ_n / μ_i`, Corollary `RTVsubs`, `main.tex:1700`). -/
def rtvSub {n : ℕ} (hn : 1 ≤ n) (h : K) (μ : Fin n → K) (i : Fin (n - 1)) : K :=
  h + μ ⟨n - 1, by omega⟩ - μ ⟨i.1, by omega⟩

theorem rtvSub_def {n : ℕ} (hn : 1 ≤ n) (h : K) (μ : Fin n → K) (i : Fin (n - 1)) :
    rtvSub hn h μ i = h + μ ⟨n - 1, by omega⟩ - μ ⟨i.1, by omega⟩ := by rfl

/-- Under `rtvSub`, the minimal node weight on EVERY top index `a : Fin n` (including the single
loose node `n - 1`) equals `n h + μ_{n-1} - μ_a`. -/
theorem minNodeWeight_rtvSub {n : ℕ} (hn : 1 ≤ n) (h : K) (μ : Fin n → K) (a : Fin n) :
    minNodeWeight (2 * n - 1) (n - 1) h (rtvSub hn h μ) ⟨a.1, by omega⟩ =
      (n : K) * h + μ ⟨n - 1, by omega⟩ - μ a := by
  by_cases ha : a.1 < n - 1
  · rw [minNodeWeight_of_lt (2 * n - 1) (n - 1) h _ _ ha, rtvSub_def]
    have hcast : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
      rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    calc
      ((n - 1 : ℕ) : K) * h + (h + μ ⟨n - 1, by omega⟩ - μ a)
        = (((n - 1 : ℕ) : K) + 1) * h + μ ⟨n - 1, by omega⟩ - μ a := by ring
      _ = (n : K) * h + μ ⟨n - 1, by omega⟩ - μ a := by rw [hcast]
  · have ha_val : a.1 = n - 1 := by have := a.2; omega
    have ha_eq : a = ⟨n - 1, by omega⟩ := Fin.ext ha_val
    rw [minNodeWeight_of_loose (2 * n - 1) (n - 1) h _ _ (by dsimp; omega) (by dsimp; omega),
      ha_eq]
    simp only [Nat.sub_add_cancel hn, add_sub_cancel_right]

/-- Elliptic Euler class of the `n × (n - 1)` matrix block
$eu^{ell}_{M'} = \prod_{i=1}^n \prod_{j=1}^{n-1} \vartheta(z_i / \gamma_j)$ (`main.tex:1692`). -/
def euEllMWeight (θ : K → K) {n : ℕ} (z : Fin n → K) (γ : Fin (n - 1) → K) : K :=
  ∏ i : Fin n, ∏ j : Fin (n - 1), θ (z i - γ j)

theorem euEllMWeight_def (θ : K → K) {n : ℕ} (z : Fin n → K) (γ : Fin (n - 1) → K) :
    euEllMWeight θ z γ = ∏ i : Fin n, ∏ j : Fin (n - 1), θ (z i - γ j) := by rfl

theorem euEllMWeight_comp_perm (θ : K → K) {n : ℕ} (z : Fin n → K) (γ : Fin (n - 1) → K)
    (w : Equiv.Perm (Fin n)) : euEllMWeight θ (z ∘ w) γ = euEllMWeight θ z γ := by
  rw [euEllMWeight_def, euEllMWeight_def]
  exact Equiv.prod_comp w fun i ↦ ∏ j : Fin (n - 1), θ (z i - γ j)

/-- Elliptic Chern class of the unipotent part of $B_{n-1}$ (corrected index order
$1 \le i < j \le n - 1$ matching Section 18 `main.tex:1646` and Example `main.tex:1708`):
$\mathcal{B}' = \prod_{1 \le i < j \le n-1} \vartheta((\gamma_i / \gamma_j) h) / \vartheta(h)$. -/
def borelEllClassWeight (θ : K → K) {n : ℕ} (h : K) (γ : Fin (n - 1) → K) : K :=
  borelEllClass θ h γ

/-- Elliptic weight quotient (Section 19, eq. `wagowe`, `main.tex:1696`):
$\mathcal{E}(\mathcal{P}_w) \cdot eu^{ell}_{M'} / \mathcal{B}'$. -/
noncomputable def ellWeightQuot (θ : K → K) {n : ℕ} (hn : 1 ≤ n) (h : K) (μ : Fin (n - 1) → K)
    (w : Equiv.Perm (Fin n)) (z : Fin n → K) (γ : Fin (n - 1) → K) : K :=
  ellClassPerm θ (2 * n - 1) (n - 1) (by omega) h 0 μ
      (embedTopPerm (by omega : n ≤ 2 * n - 1) w) (zγVec z γ) *
    euEllMWeight θ z γ / borelEllClassWeight θ h γ

/-- Simplified pole-cancelled formula for the identity elliptic weight quotient (`main.tex:1697`,
generalizing Example `main.tex:1705–1712`). -/
def ellWeightSimplified (θ : K → K) {n : ℕ} (h : K) (μ : Fin (n - 1) → K)
    (z : Fin n → K) (γ : Fin (n - 1) → K) : K :=
  (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1), θ (z i - γ j)) *
    (∏ i : Fin (n - 1), (θ (z ⟨i.1, by omega⟩ - γ i + μ i) / θ (μ i))) *
    (∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
      (θ (z ⟨i.1, by omega⟩ - γ j + h) / θ (γ i - γ j + h)))

/-- Algebraic cancellation identity for `ellWeightQuot` at `w = 1` (Section 19). -/
theorem ellWeightQuot_one_eq {θ : K → K} {n : ℕ} (hn : 1 ≤ n) {h : K}
    {μ : Fin (n - 1) → K} {z : Fin n → K} {γ : Fin (n - 1) → K}
    (hzγ : ∀ (i : Fin n) (j : Fin (n - 1)), i.1 ≤ j.1 → θ (z i - γ j) ≠ 0)
    (hh : θ h ≠ 0) :
    ellWeightQuot θ hn h μ 1 z γ = ellWeightSimplified θ h μ z γ := by
  have hcl : ellClassPerm θ (2 * n - 1) (n - 1) (by omega) h 0 μ
      (embedTopPerm (by omega : n ≤ 2 * n - 1) 1) (zγVec z γ) =
      ellMinClass θ (2 * n - 1) (n - 1) (by omega) h 0 μ (zγVec z γ) := by
    rw [embedTopPerm_one, ellClassPerm_def]
    have hspec := (exists_reduced_word (1 : Equiv.Perm (Fin (2 * n - 1)))).choose_spec
    have hlen0 : (exists_reduced_word (1 : Equiv.Perm (Fin (2 * n - 1)))).choose.length = 0 := by
      have hr := hspec.1
      rw [CoxeterSystem.IsReduced, hspec.2, CoxeterSystem.length_one] at hr
      exact hr.symm
    rw [List.eq_nil_of_length_eq_zero hlen0, ellDemazureWord_nil]
  rw [ellWeightQuot, hcl, ellMinClass_def, euEllMWeight_def, borelEllClassWeight,
    borelEllClass_def, ellWeightSimplified]
  have hM_split : (∏ i : Fin n, ∏ j : Fin (n - 1), θ (z i - γ j)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1), θ (z i - γ j)) *
        (∏ i : Fin (n - 1), θ (z ⟨i.1, by omega⟩ - γ i)) *
        (∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
          θ (z ⟨i.1, by omega⟩ - γ j)) := by
    have hsplit_top : (Finset.univ : Finset (Fin n)) =
        insert ⟨n - 1, by omega⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < n - 1) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff]; omega
    have hni_top : (⟨n - 1, by omega⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hlast_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < n - 1),
        θ (z ⟨n - 1, by omega⟩ - γ j)) = ∏ j : Fin (n - 1), θ (z ⟨n - 1, by omega⟩ - γ j) := by
      refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.2]
    have hbij : ∀ (f : Fin n → K),
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - 1), f i) =
          ∏ i : Fin (n - 1), f ⟨i.1, by omega⟩ := fun f ↦
      Finset.prod_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    conv_lhs => rw [hsplit_top]
    rw [Finset.prod_insert hni_top]
    conv_rhs =>
      rw [hsplit_top, Finset.prod_insert hni_top]
    rw [hlast_eq, hbij, hbij]
    have hinner : (∏ i : Fin (n - 1), ∏ j : Fin (n - 1), θ (z ⟨i.1, by omega⟩ - γ j)) =
        (∏ i : Fin (n - 1),
            ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1),
              θ (z ⟨i.1, by omega⟩ - γ j)) *
          (∏ i : Fin (n - 1), θ (z ⟨i.1, by omega⟩ - γ i)) *
          (∏ i : Fin (n - 1),
            ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
              θ (z ⟨i.1, by omega⟩ - γ j)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpart : (Finset.univ : Finset (Fin (n - 1))) =
          insert i ((Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 < i.1) ∪
            (Finset.univ.filter fun j : Fin (n - 1) ↦ i.1 < j.1)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff, Fin.ext_iff]; omega
      have hni : i ∉ (Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 < i.1) ∪
          (Finset.univ.filter fun j : Fin (n - 1) ↦ i.1 < j.1) := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 < i.1)
          (Finset.univ.filter fun j : Fin (n - 1) ↦ i.1 < j.1) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
      conv_lhs => rw [hpart]
      rw [Finset.prod_insert hni, Finset.prod_union hdisj]; ring
    rw [hinner]; ring
  have hmin_eq :
      (∏ i : Fin (n - 1),
        (ellDelta θ (0 + zγVec z γ ⟨i.1, by omega⟩ -
            zγVec z γ ⟨2 * n - 1 - (n - 1) + i.1, by omega⟩) (μ i) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * n - 1) ↦ 2 * n - 1 - (n - 1) + i.1 < j.1),
            ellDelta θ (0 + zγVec z γ ⟨i.1, by omega⟩ - zγVec z γ j) h)) =
      (∏ i : Fin (n - 1),
          (θ (z ⟨i.1, by omega⟩ - γ i + μ i) / (θ (z ⟨i.1, by omega⟩ - γ i) * θ (μ i)))) *
        (∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
          (θ (z ⟨i.1, by omega⟩ - γ j + h) / (θ (z ⟨i.1, by omega⟩ - γ j) * θ h))) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [zγVec_of_lt z γ _ (by dsimp; omega), zγVec_of_ge z γ _ (by dsimp; omega), ellDelta_def]
      have hi_idx : (⟨2 * n - 1 - (n - 1) + i.1 - n, by omega⟩ : Fin (n - 1)) = i :=
        Fin.ext (by dsimp; omega)
      simp only [zero_add, hi_idx]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      refine Finset.prod_bij (fun j hj ↦ ⟨j.1 - n, by
          have := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩) (fun j hj ↦ ?_)
        (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hsub : 2 * n - 1 - (n - 1) = n := by omega
        refine ⟨⟨n + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rw [hsub]; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hsub : 2 * n - 1 - (n - 1) = n := by omega
        rw [zγVec_of_lt z γ _ (by dsimp; omega), zγVec_of_ge z γ _ (by omega), ellDelta_def,
          zero_add]
  rw [hM_split, hmin_eq]
  have hne_diag : (∏ i : Fin (n - 1), θ (z ⟨i.1, by omega⟩ - γ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hzγ ⟨i.1, by omega⟩ i le_rfl
  have hne_upper : (∏ i : Fin (n - 1),
      ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
        θ (z ⟨i.1, by omega⟩ - γ j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      hzγ ⟨i.1, by omega⟩ j (le_of_lt (Finset.mem_filter.mp hj).2)
  have hne_h : (∏ i : Fin (n - 1),
      ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1), θ h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hh
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  set P_lo := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1),
    θ (z i - γ j)
  set P_diag := ∏ i : Fin (n - 1), θ (z ⟨i.1, by omega⟩ - γ i)
  set P_hi := ∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
    θ (z ⟨i.1, by omega⟩ - γ j)
  set P_mu_num := ∏ i : Fin (n - 1), θ (z ⟨i.1, by omega⟩ - γ i + μ i)
  set P_mu_den := ∏ i : Fin (n - 1), θ (μ i)
  set P_h_num := ∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
    θ (z ⟨i.1, by omega⟩ - γ j + h)
  set P_h_γ := ∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
    θ (γ i - γ j + h)
  set P_h := ∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1), θ h
  calc
    P_mu_num / (P_diag * P_mu_den) * (P_h_num / (P_hi * P_h)) * (P_lo * P_diag * P_hi) /
        (P_h_γ / P_h)
      = P_lo * (P_mu_num / P_mu_den) * (P_h_num / P_h_γ) *
          ((P_diag / P_diag) * (P_hi / P_hi) * (P_h / P_h)) := by
            rw [div_div_eq_mul_div]; ring
    _ = P_lo * (P_mu_num / P_mu_den) * (P_h_num / P_h_γ) := by
          rw [div_self hne_diag, div_self hne_upper, div_self hne_h, mul_one, mul_one, mul_one]

/-- Fixed-point specialization of `ellWeightSimplified` at `γ_j = z_{σ(j)}` (Section 19,
`main.tex:1697–1698`): equals `euEllFl θ z` if `σ = 1` and `0` if `σ ≠ 1`. -/
theorem ellWeightSimplified_restrict {θ : K → K} [IsOddRiemannTheta θ] {n : ℕ} {h : K}
    {μ : Fin (n - 1) → K} {z : Fin n → K} (σ : Equiv.Perm (Fin n))
    (hμ : ∀ i : Fin (n - 1), θ (μ i) ≠ 0)
    (hzh : ∀ a b : Fin n, a ≠ b → θ (z a - z b + h) ≠ 0) :
    ellWeightSimplified θ h μ z (fun j ↦ z (σ ⟨j.1, by omega⟩)) =
      if σ = 1 then euEllFl θ z else 0 := by
  rw [ellWeightSimplified]
  split_ifs with hσ
  · subst hσ
    have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1),
        θ (z i - z ((1 : Equiv.Perm (Fin n)) ⟨j.1, by omega⟩))) = euEllFl θ z := by
      rw [euEllFl_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      refine Finset.prod_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    have h2 : (∏ i : Fin (n - 1),
        (θ (z ⟨i.1, by omega⟩ - z ((1 : Equiv.Perm (Fin n)) ⟨i.1, by omega⟩) + μ i) / θ (μ i))) =
        1 :=
      Finset.prod_eq_one fun i _ ↦ by
        simp only [Equiv.Perm.one_apply, sub_self, zero_add]; exact div_self (hμ i)
    have h3 : (∏ i : Fin (n - 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ i.1 < j.1),
        (θ (z ⟨i.1, by omega⟩ - z ((1 : Equiv.Perm (Fin n)) ⟨j.1, by omega⟩) + h) /
          θ (z ((1 : Equiv.Perm (Fin n)) ⟨i.1, by omega⟩) -
            z ((1 : Equiv.Perm (Fin n)) ⟨j.1, by omega⟩) + h))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
        simp only [Equiv.Perm.one_apply]
        have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ :=
          fun h' ↦ ne_of_lt (Finset.mem_filter.mp hj).2 (by simpa using congrArg Fin.val h')
        exact div_self (hzh _ _ hne)
    rw [h1, h2, h3, mul_one, mul_one]
  · have hex : ∃ j : Fin n, σ j ≠ j := by
      by_contra hall; push Not at hall; exact hσ (Equiv.Perm.ext hall)
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ σ j ≠ j
    have hS : S.Nonempty := by
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := S.min' hS
    have hj₀_mem : σ j₀ ≠ j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hj₀_lt : j₀ < σ j₀ := by
      rcases lt_trichotomy j₀ (σ j₀) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq.symm hj₀_mem
      · have hfix : σ (σ j₀) = σ j₀ := by
          by_contra hne
          exact not_le_of_gt hgt (Finset.min'_le S (σ j₀)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
        exact absurd (σ.injective hfix) hj₀_mem
    have hj₀_bnd : j₀.1 < n - 1 := by have := (σ j₀).2; omega
    have hprod0 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < i.1),
        θ (z i - z (σ ⟨j.1, by omega⟩))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ j₀)) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨j₀.1, hj₀_bnd⟩, hj₀_lt⟩)
        ?_
      have heq : (⟨j₀.1, by omega⟩ : Fin n) = j₀ := rfl
      rw [heq, sub_self, IsOddRiemannTheta.zero (θ := θ)]
    rw [hprod0, zero_mul, zero_mul]

/-- **Corollary `RTVsubs` (Section 19, `main.tex:1699–1701`)**: under the RTV substitution
`μ_i := h + μ_n - μ_i` (`1 ≤ i < n`), the weight quotient `ellWeightQuot` satisfies the exact
Rimányi–Weber R-matrix recursion on `z`. -/
theorem ellWeightQuot_rMatrix_step {θ : K → K} [IsOddRiemannTheta θ] {n : ℕ} (hn : 1 ≤ n) {h : K}
    {μ : Fin n → K} {w : Equiv.Perm (Fin n)} {i : Fin (n - 1)}
    (hlen : (TauCeti.permCoxeterSystem n).length (transposition i * w) =
      (TauCeti.permCoxeterSystem n).length w + 1)
    {z : Fin n → K} {γ : Fin (n - 1) → K}
    (hz : ∀ a b : Fin (2 * n - 1), a ≠ b → θ (zγVec z γ a - zγVec z γ b) ≠ 0)
    (hh : θ h ≠ 0)
    (hinv : ∀ ν ∈ invWeightMultiset (2 * n - 1) (n - 1) h (rtvSub hn h μ) 1
        (embedTopPerm (by omega : n ≤ 2 * n - 1) (transposition i * w)), θ ν ≠ 0) :
    ellWeightQuot θ hn h (rtvSub hn h μ) (transposition i * w) z γ =
      ellDemazure θ h i (μ (w⁻¹ (strandSucc i)) - μ (w⁻¹ (strand i)))
        (fun z' ↦ ellWeightQuot θ hn h (rtvSub hn h μ) w z' γ) z := by
  obtain ⟨ω, hred, hprod⟩ := exists_reduced_word w
  have hred_cons : (TauCeti.permCoxeterSystem n).IsReduced (i :: ω) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple,
      hprod, hlen, List.length_cons, ← hprod, hred]
  have hprod_cons : (TauCeti.permCoxeterSystem n).wordProd (i :: ω) = transposition i * w := by
    rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, hprod]
  let i2 : Fin (2 * n - 1 - 1) := embedTopIdx (by omega : n ≤ 2 * n - 1) i
  have hred_m : (TauCeti.permCoxeterSystem (2 * n - 1)).IsReduced
      (i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n - 1))) := by
    simpa [i2] using isReduced_map_embedTopIdx (by omega : n ≤ 2 * n - 1) hred_cons
  have hprod_m : (TauCeti.permCoxeterSystem (2 * n - 1)).wordProd
      (i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n - 1))) =
      embedTopPerm (by omega : n ≤ 2 * n - 1) (transposition i * w) := by
    rw [show i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n - 1)) =
        (i :: ω).map (embedTopIdx (by omega : n ≤ 2 * n - 1)) from rfl,
      wordProd_map_embedTopIdx, hprod_cons]
  have hred_w : (TauCeti.permCoxeterSystem (2 * n - 1)).IsReduced
      (ω.map (embedTopIdx (by omega : n ≤ 2 * n - 1))) :=
    isReduced_map_embedTopIdx (by omega : n ≤ 2 * n - 1) hred
  have hprod_w : (TauCeti.permCoxeterSystem (2 * n - 1)).wordProd
      (ω.map (embedTopIdx (by omega : n ≤ 2 * n - 1))) =
      embedTopPerm (by omega : n ≤ 2 * n - 1) w := by
    rw [wordProd_map_embedTopIdx, hprod]
  have hinv_w : ∀ ν ∈ invWeightMultiset (2 * n - 1) (n - 1) h (rtvSub hn h μ) 1
      (embedTopPerm (by omega : n ≤ 2 * n - 1) w), θ ν ≠ 0 := by
    intro ν hν
    have hms_w := wordParams_multiset_eq_invWeightMultiset (m := 2 * n - 1) (n - 1) h
      (rtvSub hn h μ) 1 hred_w
    rw [hprod_w] at hms_w
    have hms_c := wordParams_multiset_eq_invWeightMultiset (m := 2 * n - 1) (n - 1) h
      (rtvSub hn h μ) 1 hred_m
    rw [hprod_m] at hms_c
    have hmem_l : ν ∈ wordParams (minNodeWeight (2 * n - 1) (n - 1) h
        (rtvSub hn h μ ∘ (1 : Equiv.Perm (Fin (n - 1)))))
        (ω.map (embedTopIdx (by omega : n ≤ 2 * n - 1))) :=
      Multiset.mem_coe.mp (hms_w.symm ▸ hν)
    have hmem_c : ν ∈ wordParams (minNodeWeight (2 * n - 1) (n - 1) h
        (rtvSub hn h μ ∘ (1 : Equiv.Perm (Fin (n - 1)))))
        (i2 :: ω.map (embedTopIdx (by omega : n ≤ 2 * n - 1))) := by
      rw [wordParams_cons]; exact List.mem_cons_of_mem _ hmem_l
    exact hinv ν (hms_c ▸ Multiset.mem_coe.mpr hmem_c)
  have hcl_c := ellClassPerm_eq_word (θ := θ) (by omega : 2 * (n - 1) ≤ 2 * n - 1) (h := h)
    (u := 0) (μ := rtvSub hn h μ) hred_m hprod_m hz hh hinv
  have hcl_w := ellClassPerm_eq_word (θ := θ) (by omega : 2 * (n - 1) ≤ 2 * n - 1) (h := h)
    (u := 0) (μ := rtvSub hn h μ) hred_w hprod_w hz hh hinv_w
  have hz_sw : ∀ a b : Fin (2 * n - 1), a ≠ b →
      θ (zγVec (z ∘ transposition i) γ a - zγVec (z ∘ transposition i) γ b) ≠ 0 := by
    intro a b hab
    rw [← zγVec_comp_embedTopPerm hn]
    exact hz _ _ (fun h' ↦ hab
      ((embedTopPerm (by omega : n ≤ 2 * n - 1) (transposition i)).injective h'))
  have hcl_w_sw := ellClassPerm_eq_word (θ := θ) (by omega : 2 * (n - 1) ≤ 2 * n - 1) (h := h)
    (u := 0) (μ := rtvSub hn h μ) hred_w hprod_w hz_sw hh hinv_w
  have hν_eq :
      minNodeWeight (2 * n - 1) (n - 1) h (rtvSub hn h μ)
          ((embedTopPerm (by omega : n ≤ 2 * n - 1) w)⁻¹ (strand i2)) -
        minNodeWeight (2 * n - 1) (n - 1) h (rtvSub hn h μ)
          ((embedTopPerm (by omega : n ≤ 2 * n - 1) w)⁻¹ (strandSucc i2)) =
      μ (w⁻¹ (strandSucc i)) - μ (w⁻¹ (strand i)) := by
    rw [← embedTopPerm_inv]
    have hsi : (strand i2).1 < n := by rw [val_strand]; dsimp [i2]; rw [val_embedTopIdx]; omega
    have hssi : (strandSucc i2).1 < n := by
      rw [val_strandSucc]; dsimp [i2]; rw [val_embedTopIdx]; omega
    rw [embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n - 1) w⁻¹ _ hsi,
      embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n - 1) w⁻¹ _ hssi,
      minNodeWeight_rtvSub hn h μ, minNodeWeight_rtvSub hn h μ]
    have hs1 : (⟨(strand i2).1, hsi⟩ : Fin n) = strand i :=
      Fin.ext (by simp [val_strand, i2])
    have hs2 : (⟨(strandSucc i2).1, hssi⟩ : Fin n) = strandSucc i :=
      Fin.ext (by simp [val_strandSucc, i2])
    simp only [hs1, hs2]; ring
  rw [ellWeightQuot, hcl_c, ellDemazureWord_cons, hprod_w, hν_eq, ellDemazure_def, ellDemazure_def]
  have hz_s : zγVec z γ (strand i2) = z (strand i) := by
    rw [zγVec_of_lt z γ _ (by rw [val_strand]; dsimp [i2]; rw [val_embedTopIdx]; omega)]
    exact congrArg z (Fin.ext (by simp [val_strand, i2]))
  have hz_ss : zγVec z γ (strandSucc i2) = z (strandSucc i) := by
    rw [zγVec_of_lt z γ _ (by rw [val_strandSucc]; dsimp [i2]; rw [val_embedTopIdx]; omega)]
    exact congrArg z (Fin.ext (by simp [val_strandSucc, i2]))
  have hcomp : zγVec z γ ∘ transposition i2 = zγVec (z ∘ transposition i) γ := by
    rw [← embedTopPerm_transposition (by omega : n ≤ 2 * n - 1) i, zγVec_comp_embedTopPerm hn]
  rw [hz_s, hz_ss, hcomp, ← hcl_w, ← hcl_w_sw, ellWeightQuot, ellWeightQuot,
    euEllMWeight_comp_perm θ z γ (transposition i)]
  ring

/-- **Corollary `RTVsubs` uniqueness (Section 19, `main.tex:1699–1701`)**: any elliptic weight
function family `W w z γ` satisfying the Rimányi–Weber R-matrix recursion on `z` and agreeing with
`ellWeightQuot` at `w = 1` under `rtvSub` equals `ellWeightQuot` for every `w : Equiv.Perm (Fin n)`.
-/
theorem ellWeight_eq_ellWeightQuot {θ : K → K} [IsOddRiemannTheta θ] {n : ℕ} (hn : 1 ≤ n) {h : K}
    {μ : Fin n → K}
    (W : Equiv.Perm (Fin n) → (Fin n → K) → (Fin (n - 1) → K) → K)
    (hW_one : ∀ (z : Fin n → K) (γ : Fin (n - 1) → K),
      W 1 z γ = ellWeightQuot θ hn h (rtvSub hn h μ) 1 z γ)
    (hW_step : ∀ (w : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
      (TauCeti.permCoxeterSystem n).length (transposition i * w) =
        (TauCeti.permCoxeterSystem n).length w + 1 →
      ∀ (z : Fin n → K) (γ : Fin (n - 1) → K),
        W (transposition i * w) z γ =
          ellDemazure θ h i (μ (w⁻¹ (strandSucc i)) - μ (w⁻¹ (strand i)))
            (fun z' ↦ W w z' γ) z)
    (w : Equiv.Perm (Fin n)) (z : Fin n → K) (γ : Fin (n - 1) → K)
    (hz : ∀ (u : Equiv.Perm (Fin n)) (a b : Fin (2 * n - 1)), a ≠ b →
      θ (zγVec (z ∘ u) γ a - zγVec (z ∘ u) γ b) ≠ 0)
    (hh : θ h ≠ 0)
    (hμ : ∀ a b : Fin n, a ≠ b → θ (μ a - μ b) ≠ 0) :
    W w z γ = ellWeightQuot θ hn h (rtvSub hn h μ) w z γ := by
  have hinv_all : ∀ (v : Equiv.Perm (Fin n)) (ν : K),
      ν ∈ invWeightMultiset (2 * n - 1) (n - 1) h (rtvSub hn h μ) 1
        (embedTopPerm (by omega : n ≤ 2 * n - 1) v) → θ ν ≠ 0 := by
    intro v ν hν
    rw [invWeightMultiset_def, Multiset.mem_map] at hν
    rcases hν with ⟨p, hp, rfl⟩
    rw [Finset.mem_val, Finset.mem_filter] at hp
    have hp1 : p.1.1 < n := by
      by_contra hge
      have h1 : n ≤ p.1.1 := Nat.le_of_not_lt hge
      have h2 : n ≤ p.2.1 := le_trans h1 (le_of_lt hp.2.1)
      rw [embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n - 1) v p.1 h1,
        embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n - 1) v p.2 h2] at hp
      exact not_lt_of_gt hp.2.1 hp.2.2
    have hp2 : p.2.1 < n := by
      by_contra hge
      have h2 : n ≤ p.2.1 := Nat.le_of_not_lt hge
      rw [embedTopPerm_apply_of_lt (by omega : n ≤ 2 * n - 1) v p.1 hp1,
        embedTopPerm_apply_of_ge (by omega : n ≤ 2 * n - 1) v p.2 h2] at hp
      have := (v ⟨p.1.1, hp1⟩).2
      exact absurd hp.2.2 (by simp only [Fin.lt_def]; omega)
    simp only [Equiv.Perm.coe_one, Function.comp_id]
    have h1 : p.1 = ⟨(⟨p.1.1, hp1⟩ : Fin n).1, by omega⟩ := rfl
    have h2 : p.2 = ⟨(⟨p.2.1, hp2⟩ : Fin n).1, by omega⟩ := rfl
    rw [h1, h2, minNodeWeight_rtvSub hn h μ, minNodeWeight_rtvSub hn h μ]
    rw [show (n : K) * h + μ ⟨n - 1, by omega⟩ - μ ⟨p.1.1, hp1⟩ -
        ((n : K) * h + μ ⟨n - 1, by omega⟩ - μ ⟨p.2.1, hp2⟩) =
        μ ⟨p.2.1, hp2⟩ - μ ⟨p.1.1, hp1⟩ by ring]
    exact hμ ⟨p.2.1, hp2⟩ ⟨p.1.1, hp1⟩
      (fun h' ↦ ne_of_lt hp.2.1 (Fin.ext (congrArg Fin.val h').symm))
  have hmain : ∀ (ℓ : ℕ) (v : Equiv.Perm (Fin n)),
      (TauCeti.permCoxeterSystem n).length v = ℓ →
      ∀ u : Equiv.Perm (Fin n),
        W v (z ∘ u) γ = ellWeightQuot θ hn h (rtvSub hn h μ) v (z ∘ u) γ := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro v hv u
        have hv1 : v = 1 := (TauCeti.permCoxeterSystem n).length_eq_zero_iff.mp hv
        subst hv1; exact hW_one (z ∘ u) γ
    | succ k ih =>
        intro v hv u
        obtain ⟨ω, hred, hprod⟩ := exists_reduced_word v
        cases ω with
        | nil =>
            rw [CoxeterSystem.IsReduced, hprod, hv] at hred; exact absurd hred (by simp)
        | cons i ω' =>
            let cs := TauCeti.permCoxeterSystem n
            let v' := cs.wordProd ω'
            have hv_eq : v = transposition i * v' := by
              rw [← hprod, CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple]
            have hlen_t : ω'.length = k := by
              have hlen_c : (i :: ω').length = k + 1 := hred.symm.trans (hprod ▸ hv)
              simpa using hlen_c
            have hle1 : cs.length v' ≤ k := by rw [← hlen_t]; exact cs.length_wordProd_le ω'
            have hle2 : k + 1 ≤ 1 + cs.length v' := by
              have htri := cs.length_mul_le (cs.simple i) v'
              rw [cs.length_simple, TauCeti.permCoxeterSystem_simple, ← hv_eq, hv] at htri
              exact htri
            have hv'_len : cs.length v' = k := by omega
            have hstep : cs.length (transposition i * v') = cs.length v' + 1 := by
              rw [← hv_eq, hv, hv'_len]
            rw [hv_eq, hW_step v' i hstep (z ∘ u) γ,
              ellWeightQuot_rMatrix_step hn hstep (hz u) hh (hinv_all (transposition i * v')),
              ellDemazure_def, ellDemazure_def, ih v' hv'_len u,
              show (z ∘ u) ∘ transposition i = z ∘ (u * transposition i) from rfl,
              ih v' hv'_len (u * transposition i)]
  simpa using hmain ((TauCeti.permCoxeterSystem n).length w) w rfl 1

/-- **Example (Section 19, `main.tex:1702–1714`)**: explicit expansion of `ellMinClass` and
`ellWeightSimplified` for `n = 3, m = 5, r = 2`. -/
theorem example_weight_n3 (θ : K → K) (h : K) (μ : Fin 2 → K) (z : Fin 3 → K) (γ : Fin 2 → K) :
    ellMinClass θ 5 2 (by omega) h 0 μ (zγVec z γ) =
      ellDelta θ (z 0 - γ 0) (μ 0) * ellDelta θ (z 1 - γ 1) (μ 1) *
        ellDelta θ (z 0 - γ 1) h ∧
    ellWeightSimplified θ h μ z γ =
      θ (z 1 - γ 0) * θ (z 2 - γ 0) * θ (z 2 - γ 1) *
        (θ (z 0 - γ 1 + h) / θ (γ 0 - γ 1 + h)) *
        (θ (z 0 - γ 0 + μ 0) / θ (μ 0)) *
        (θ (z 1 - γ 1 + μ 1) / θ (μ 1)) := by
  constructor
  · rw [ellMinClass_def, Fin.prod_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 5 ↦ 5 - 2 + 0 < j.1) = {4} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 5 ↦ 5 - 2 + 1 < j.1) = ∅ := by decide
    simp only [Fin.val_zero, Fin.val_one, hf0, hf1, Finset.prod_singleton, Finset.prod_empty,
      mul_one, zero_add]
    have h0 : zγVec z γ 0 = z 0 := zγVec_of_lt z γ 0 (by decide)
    have h1 : zγVec z γ 1 = z 1 := zγVec_of_lt z γ 1 (by decide)
    have h3 : zγVec z γ 3 = γ 0 := zγVec_of_ge z γ 3 (by decide)
    have h4 : zγVec z γ 4 = γ 1 := zγVec_of_ge z γ 4 (by decide)
    change ellDelta θ (zγVec z γ 0 - zγVec z γ 3) (μ 0) *
        ellDelta θ (zγVec z γ 0 - zγVec z γ 4) h *
        ellDelta θ (zγVec z γ 1 - zγVec z γ 4) (μ 1) = _
    rw [h0, h1, h3, h4]; ring
  · rw [ellWeightSimplified, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_two]
    have ha0 : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < (0 : Fin 3).1) = ∅ := by decide
    have ha1 : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < (1 : Fin 3).1) = {0} := by decide
    have ha2 : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < (2 : Fin 3).1) = {0, 1} := by decide
    have hb0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2).1 < j.1) = {1} := by decide
    have hb1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2).1 < j.1) = ∅ := by decide
    rw [ha0, ha1, ha2, hb0, hb1]
    simp only [Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), one_mul, mul_one,
      Fin.val_zero, Fin.val_one]
    change θ (z 1 - γ 0) * (θ (z 2 - γ 0) * θ (z 2 - γ 1)) *
        (θ (z 0 - γ 0 + μ 0) / θ (μ 0) * (θ (z 1 - γ 1 + μ 1) / θ (μ 1))) *
        (θ (z 0 - γ 1 + h) / θ (γ 0 - γ 1 + h)) = _
    ring

/-- **Erratum counterexample (`main.tex:1694`, Section 19)**: the printed definition
$\mathcal{B}'_{\mathrm{printed}} = \prod_{n > i > j \ge 1} \vartheta((\gamma_i / \gamma_j) h) /
\vartheta(h)$ disagrees with the corrected definition $\mathcal{B}' = \prod_{1 \le i < j \le n-1}
\vartheta((\gamma_i / \gamma_j) h) / \vartheta(h)$ (which matches Section 18 `main.tex:1646` and
the paper's own `n = 3` Example at `main.tex:1708`). On `normTheta τ` for every `τ : UpperHalfPlane`
at `n = 3`, `γ = ![0, 1/2]`, `h = 1/4`, both factors are nonzero and exact negatives. -/
theorem paper_borelWeight_index_false (τ : UpperHalfPlane) :
    let θ := normTheta τ
    let h : ℂ := 1 / 4
    let γ : Fin 2 → ℂ := ![(0 : ℂ), 1 / 2]
    let B'_printed : ℂ :=
      ∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.1 < i.1),
        (θ (γ i - γ j + h) / θ h)
    B'_printed ≠ borelEllClassWeight (n := 3) θ h γ ∧
    B'_printed = -borelEllClassWeight (n := 3) θ h γ ∧
    borelEllClassWeight (n := 3) θ h γ ≠ 0 := by
  intro θ h γ B'_printed
  have hB_pr : B'_printed = θ (3 / 4) / θ (1 / 4) := by
    dsimp only [B'_printed]
    rw [Fin.prod_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < (0 : Fin 2).1) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < (1 : Fin 2).1) = {0} := by decide
    rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton, one_mul]
    simp [γ, h]; norm_num
  have hB_cor : borelEllClassWeight (n := 3) θ h γ = θ (-(1 / 4 : ℂ)) / θ (1 / 4) := by
    rw [borelEllClassWeight, borelEllClass_def, Fin.prod_univ_two]
    have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2).1 < j.1) = {1} := by decide
    have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2).1 < j.1) = ∅ := by decide
    rw [hf0, hf1, Finset.prod_empty, Finset.prod_singleton, mul_one]
    simp [γ, h]; norm_num
  have hneg : θ (3 / 4 : ℂ) = -θ (-(1 / 4 : ℂ)) := by
    rw [show (3 / 4 : ℂ) = -(1 / 4 : ℂ) + 1 by norm_num]
    exact normTheta_add_one τ (-(1 / 4 : ℂ))
  have hne1 : θ (-(1 / 4 : ℂ)) ≠ 0 :=
    normTheta_real_ne_zero τ (by simp) (by norm_num) (by norm_num)
  have hne2 : θ (1 / 4 : ℂ) ≠ 0 :=
    normTheta_real_ne_zero τ (by simp) (by norm_num) (by norm_num)
  have hB_ne : borelEllClassWeight (n := 3) θ h γ ≠ 0 := by
    rw [hB_cor]; exact div_ne_zero hne1 hne2
  have hB_eq : B'_printed = -borelEllClassWeight (n := 3) θ h γ := by
    rw [hB_pr, hB_cor, hneg, neg_div]
  refine ⟨fun heq ↦ ?_, hB_eq, hB_ne⟩
  rw [hB_eq] at heq
  have h2 : (2 : ℂ) * borelEllClassWeight (n := 3) θ h γ = 0 := by linear_combination -heq
  exact hB_ne ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end EllipticWeightFunction

/-! ### 2. Section 20: Boundary Divisor Multiplicities and Example `m = 3, r = 1` -/

section GeometricMeaning

variable {K : Type*} [CommRing K]

/-- Boundary-divisor multiplicity formula (Section 20, `main.tex:1725`):
for an admissible coefficient $\nu = \mu_a^s \mu_b^t / h^k$ with $\mu_i = h^{1 - \lambda_i}$,
the boundary multiplicity is $\alpha_1 = 1 + k + s \lambda_a + t \lambda_b - s - t$. -/
def boundaryMult (k s t : ℤ) (lama lamb : K) : K :=
  1 + (k : K) + (s : K) * lama + (t : K) * lamb - (s : K) - (t : K)

theorem boundaryMult_def (k s t : ℤ) (lama lamb : K) :
    boundaryMult k s t lama lamb =
      1 + (k : K) + (s : K) * lama + (t : K) * lamb - (s : K) - (t : K) := by
  rfl

/-- Exact algebraic equivalence (Section 20, `main.tex:1727`):
$s(1 - \lambda_a) h + t(1 - \lambda_b) h - k h = (1 - \alpha_1) h$. -/
theorem boundaryMult_eq (k s t : ℤ) (lama lamb h : K) :
    (s : K) * ((1 - lama) * h) + (t : K) * ((1 - lamb) * h) - (k : K) * h =
      (1 - boundaryMult k s t lama lamb) * h := by
  rw [boundaryMult_def]; ring

/-- Scaled node weight `c(i)` such that `minNodeWeight m r h (fun a ↦ (1 - lam a) * h) i = c(i) * h`
(Section 20). -/
def nodeMultCoeff (m r : ℕ) (lam : Fin r → K) (i : Fin m) : K :=
  if hi : i.1 < r then (r : K) + (1 - lam ⟨i.1, hi⟩)
  else if _ : i.1 < m - r then ((i.1 + 1 : ℕ) : K)
  else ((m - r + 1 : ℕ) : K) - (1 - lam ⟨i.1 - (m - r), by omega⟩)

theorem minNodeWeight_eq_nodeMultCoeff_mul (m r : ℕ) (lam : Fin r → K) (h : K) (i : Fin m) :
    minNodeWeight m r h (fun a ↦ (1 - lam a) * h) i = nodeMultCoeff m r lam i * h := by
  rw [minNodeWeight_def, nodeMultCoeff]
  split_ifs <;> ring

/-- Inductive boundary-divisor multiplicities `α_1, ..., α_ℓ` attached to a word `ω`
(Section 20, `main.tex:1722–1728`). -/
noncomputable def wordBoundaryMults (m r : ℕ) (lam : Fin r → K) (ω : List (Fin (m - 1))) : List K :=
  (wordParams (nodeMultCoeff m r lam) ω).map (fun c ↦ 1 - c)

/-- Every admissible parameter `ν_j` of `wordParams` along `ω` (with `μ_a = (1 - lam a) h`) equals
`(1 - α_j) h` for the corresponding boundary-divisor multiplicity `α_j` in `wordBoundaryMults`. -/
theorem wordParams_eq_one_sub_boundaryMults (m r : ℕ) (lam : Fin r → K) (h : K)
    (ω : List (Fin (m - 1))) :
    wordParams (minNodeWeight m r h (fun a ↦ (1 - lam a) * h)) ω =
      (wordBoundaryMults m r lam ω).map (fun α ↦ (1 - α) * h) := by
  rw [wordBoundaryMults, List.map_map]
  induction ω with
  | nil => simp [wordParams_nil]
  | cons i ω ih =>
      simp only [wordParams_cons, List.map_cons, Function.comp_apply, ih,
        minNodeWeight_eq_nodeMultCoeff_mul]
      congr 1; ring

/-- Resolution chart conjugation and link-pattern matrix for Example `m = 3, r = 1`
(Section 20, `main.tex:1731–1743`): `P = s_1 s_2 • P^{min}_{3,1}` represents `E_{2,1}` and
`g₁(z) g₂(y) N(x) (g₁(z) g₂(y))⁻¹ = !![x y z, -x y, x; x y z^2, -x y z, x z; 0, 0, 0]`. -/
theorem example_31_pattern_and_resolution (x y z : K) :
    let s₁ : Equiv.Perm (Fin 3) := transposition (n := 3) ⟨0, by omega⟩
    let s₂ : Equiv.Perm (Fin 3) := transposition (n := 3) ⟨1, by omega⟩
    let P : LabelledLinkPattern 3 1 := (s₁ * s₂) • minLinkPattern 3 1 (by omega)
    let g₁ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; z, 1, 0; 0, 0, 1]
    let g₂ : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, y, 1]
    let g₁Inv : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; -z, 1, 0; 0, 0, 1]
    let g₂Inv : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, 0; 0, -y, 1]
    let N : Matrix (Fin 3) (Fin 3) K := !![0, 0, x; 0, 0, 0; 0, 0, 0]
    patternMatrix (R := K) P = !![0, 0, 0; 1, 0, 0; 0, 0, 0] ∧
    (g₁ * g₂) * (g₂Inv * g₁Inv) = 1 ∧
    (g₁ * g₂) * N * (g₂Inv * g₁Inv) =
      !![x * y * z, -(x * y), x; x * y * z ^ 2, -(x * y * z), x * z; 0, 0, 0] := by
  intro s₁ s₂ P g₁ g₂ g₁Inv g₂Inv N
  have hs1 : s₁ = Equiv.swap (0 : Fin 3) 1 := by
    dsimp [s₁]; rw [transposition_eq_swap,
      show strand (n := 3) 0 = 0 from Fin.ext (val_strand _),
      show strandSucc (n := 3) 0 = 1 from Fin.ext (val_strandSucc _)]
  have hs2 : s₂ = Equiv.swap (1 : Fin 3) 2 := by
    dsimp [s₂]; rw [transposition_eq_swap,
      show strand (n := 3) 1 = 1 from Fin.ext (val_strand _),
      show strandSucc (n := 3) 1 = 2 from Fin.ext (val_strandSucc _)]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [patternMatrix_apply]
    have ht : P.target 0 = 1 := by
      simp only [P, perm_smul_target, minLinkPattern_target, Equiv.Perm.mul_apply, hs1, hs2]; decide
    have hs : P.source 0 = 0 := by
      simp only [P, perm_smul_source, minLinkPattern_source, Equiv.Perm.mul_apply, hs1, hs2]; decide
    fin_cases i <;> fin_cases j <;>
      simp [ht, hs, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g₁, g₂, g₁Inv, g₂Inv, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g₁, g₂, g₁Inv, g₂Inv, N, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Exact admissible parameters and boundary-divisor multiplicities for Example `m = 3, r = 1`
(Section 20, `main.tex:1750–1766`): `ω = [s_1, s_2]` yields `ν_1 = 2 μ - 2 h`, `ν_2 = μ - h` and
`α_1 = 2 λ + 1`, `α_2 = λ + 1`. -/
theorem example_31_boundary_mults (h : K) (μ lam : Fin 1 → K) :
    let ω : List (Fin (3 - 1)) := [⟨0, by omega⟩, ⟨1, by omega⟩]
    wordParams (minNodeWeight 3 1 h μ) ω = [2 * μ 0 - 2 * h, μ 0 - h] ∧
    wordBoundaryMults 3 1 lam ω = [2 * lam 0 + 1, lam 0 + 1] := by
  intro ω
  have hs2 : transposition (n := 3) ⟨1, by omega⟩ = Equiv.swap (1 : Fin 3) 2 := by
    rw [transposition_eq_swap,
      show strand (n := 3) ⟨1, by omega⟩ = 1 from Fin.ext (val_strand _),
      show strandSucc (n := 3) ⟨1, by omega⟩ = 2 from Fin.ext (val_strandSucc _)]
  have hinv2 : (transposition (n := 3) ⟨1, by omega⟩)⁻¹ = Equiv.swap (1 : Fin 3) 2 := by
    rw [hs2, Equiv.swap_inv]
  have hst0 : strand (n := 3) ⟨0, by omega⟩ = 0 := Fin.ext (val_strand _)
  have hss0 : strandSucc (n := 3) ⟨0, by omega⟩ = 1 := Fin.ext (val_strandSucc _)
  have hst1 : strand (n := 3) ⟨1, by omega⟩ = 1 := Fin.ext (val_strand _)
  have hss1 : strandSucc (n := 3) ⟨1, by omega⟩ = 2 := Fin.ext (val_strandSucc _)
  constructor
  · simp only [ω, wordParams_cons, wordParams_nil, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, inv_one,
      Equiv.Perm.one_apply, hinv2, hst0, hss0, hst1, hss1,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
      show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]
    simp only [minNodeWeight_def]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl) <;> (simp; ring)
  · simp only [ω, wordBoundaryMults, wordParams_cons, wordParams_nil, List.map_cons, List.map_nil,
      CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple,
      mul_one, inv_one, Equiv.Perm.one_apply, hinv2, hst0, hss0, hst1, hss1,
      show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
      show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]
    simp only [nodeMultCoeff]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl) <;> (simp; ring)

end GeometricMeaning

/-! ### 3. Non-Vacuity Elliptic Witnesses on `normTheta UpperHalfPlane.I` -/

section NonVacuityWitnesses

/-- Concrete `n = 3` non-vacuity witness on `normTheta UpperHalfPlane.I` instantiating both the
Section 18 Schubert cancellation/restriction identities and the Section 19 weight-function
cancellation/restriction identities. -/
theorem schubert_weight_normTheta_I_n3 :
    let θ := normTheta UpperHalfPlane.I
    let h : ℂ := 1 / 17
    let μ3 : Fin 3 → ℂ := ![(1 / 7 : ℂ), 2 / 7, 3 / 7]
    let μ2 : Fin 2 → ℂ := ![(1 / 7 : ℂ), 2 / 7]
    let x3 : Fin 3 → ℂ := ![(0 : ℂ), 1 / 11, 2 / 11]
    let y3 : Fin 3 → ℂ := ![(1 / 29 : ℂ), 3 / 29, 5 / 29]
    let γ2 : Fin 2 → ℂ := ![(1 / 29 : ℂ), 3 / 29]
    let s0 : Equiv.Perm (Fin 3) := transposition (n := 3) ⟨0, by omega⟩
    ellLocRed θ h μ3 1 x3 y3 = ellLocRedSimplified θ h μ3 x3 y3 ∧
    ellLocRedSimplified θ h μ3 x3 (x3 ∘ (1 : Equiv.Perm (Fin 3))) = 1 ∧
    ellLocRedSimplified θ h μ3 x3 (x3 ∘ s0) = 0 ∧
    ellWeightQuot θ (by omega) h μ2 1 x3 γ2 = ellWeightSimplified θ h μ2 x3 γ2 ∧
    ellWeightSimplified θ h μ2 x3 (fun j ↦ x3 ((1 : Equiv.Perm (Fin 3)) ⟨j.1, by omega⟩)) =
      euEllFl θ x3 ∧
    ellWeightSimplified θ h μ2 x3 (fun j ↦ x3 (s0 ⟨j.1, by omega⟩)) = 0 := by
  intro θ h μ3 μ2 x3 y3 γ2 s0
  have : IsOddRiemannTheta θ := isOddRiemannTheta_normTheta UpperHalfPlane.I
  have hs0_ne : s0 ≠ 1 := by
    intro h1
    have h0 := congrArg (fun g : Equiv.Perm (Fin 3) ↦ g 0) h1
    have : s0 0 = 1 := by
      dsimp [s0]; rw [transposition_eq_swap,
        show strand (n := 3) 0 = 0 from Fin.ext (val_strand _),
        show strandSucc (n := 3) 0 = 1 from Fin.ext (val_strandSucc _),
        Equiv.swap_apply_left]
    rw [this] at h0; exact absurd h0 (by decide)
  have hxy : ∀ i j : Fin 3, i.1 ≤ j.1 → θ (x3 i - y3 j) ≠ 0 := by
    intro i j _
    fin_cases i <;> fin_cases j <;>
      exact normTheta_real_ne_zero _ (by simp [x3, y3]) (by norm_num [x3, y3])
        (by norm_num [x3, y3])
  have hxγ : ∀ (i : Fin 3) (j : Fin 2), i.1 ≤ j.1 → θ (x3 i - γ2 j) ≠ 0 := by
    intro i j _
    fin_cases i <;> fin_cases j <;>
      exact normTheta_real_ne_zero _ (by simp [x3, γ2]) (by norm_num [x3, γ2])
        (by norm_num [x3, γ2])
  have hx : ∀ a b : Fin 3, a ≠ b → θ (x3 a - x3 b) ≠ 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      exact normTheta_real_ne_zero _ (by simp [x3]) (by norm_num [x3]) (by norm_num [x3])
  have hxh : ∀ a b : Fin 3, a ≠ b → θ (x3 a - x3 b + h) ≠ 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      exact normTheta_real_ne_zero _ (by simp [x3, h]) (by norm_num [x3, h]) (by norm_num [x3, h])
  have hμ3 : ∀ i : Fin 3, θ (μ3 i) ≠ 0 := fun i ↦ by
    fin_cases i <;>
      exact normTheta_real_ne_zero _ (by simp [μ3]) (by norm_num [μ3]) (by norm_num [μ3])
  have hμ2 : ∀ i : Fin 2, θ (μ2 i) ≠ 0 := fun i ↦ by
    fin_cases i <;>
      exact normTheta_real_ne_zero _ (by simp [μ2]) (by norm_num [μ2]) (by norm_num [μ2])
  have hh : θ h ≠ 0 :=
    normTheta_real_ne_zero _ (by simp [h]) (by norm_num [h]) (by norm_num [h])
  refine ⟨ellLocRed_one_eq hxy hh,
    by simpa using ellLocRedSimplified_restrict (θ := θ) (h := h) (μ := μ3) (x := x3) 1 hx hμ3 hxh,
    by simpa [hs0_ne] using
      ellLocRedSimplified_restrict (θ := θ) (h := h) (μ := μ3) (x := x3) s0 hx hμ3 hxh,
    ellWeightQuot_one_eq (by omega) hxγ hh,
    by simpa using ellWeightSimplified_restrict (θ := θ) (h := h) (μ := μ2) (z := x3) 1 hμ2 hxh,
    by simpa [hs0_ne] using
      ellWeightSimplified_restrict (θ := θ) (h := h) (μ := μ2) (z := x3) s0 hμ2 hxh⟩

end NonVacuityWitnesses

end Papers.arxiv_2404_08911
