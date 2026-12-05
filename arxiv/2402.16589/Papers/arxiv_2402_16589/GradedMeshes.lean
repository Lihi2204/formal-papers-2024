module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_16589.PolarComparison

/-!
# Uniform and Graded Isogeometric Knot Vectors and Bézier Meshes

Formalization of the uniform and graded knot vectors, breakpoints, parametric Bézier meshes
`\widehat{\mathcal{M}}` and `\widehat{\mathcal{M}}^\mu`, physical Bézier meshes `\mathcal{M}`
and `\mathcal{M}^\mu`, interior knot multiplicities, and polar-cell identifications from
Section 4.4.1 of T. Apel and P. Zilk (`arXiv:2402.16589`).

## Main declarations
* Uniform refinement knots and meshes: `meshStep`, `uniformBreakpoint`, `uniformRadialKnot`,
  `uniformAngularKnot`, `uniformAngularKnot_multiplicities`, `uniformParamCell`,
  `uniformPhysCell`, `uniformMesh_properties`, `existsUnique_coarseMesh_superset_uniformCell`.
* Graded radial knots and meshes: `gradedBreakpoint`, `gradedRadialKnot`, `gradedParamCell`,
  `gradedPhysCell`, `gradedCell_one_eq_uniformCell`, `gradedMesh_properties`.

## Source correspondence
`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
* Section 4.4.1 (`\label{eq: uniform refinement knot vector 1}`,
  `\label{eq: uniform refined parametric mesh}`, `\label{eq: knot vector graded mesh refinement}`,
  `\label{eq: graded vector of breakpoints}`, lines 1120–1169).
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2402_16589

/-! ### 1. Uniform Refinement Knot Vectors and Bézier Meshes -/

/-- Uniform parametric step size `h = 1 / J`. -/
noncomputable def meshStep (J : ℕ) : ℝ := 1 / (J : ℝ)
@[simp, grind =] theorem meshStep_apply (J : ℕ) : meshStep J = 1 / (J : ℝ) := by rfl

/-- Strict positivity of `meshStep J` for `1 ≤ J`. -/
theorem meshStep_pos {J : ℕ} (hJ : 1 ≤ J) : 0 < meshStep J := by rw [meshStep_apply]; positivity

/-- Equidistant breakpoint `ζ_j = j / J = j * h` (`0 ≤ j ≤ J`). -/
noncomputable def uniformBreakpoint (J j : ℕ) : ℝ := (j : ℝ) / (J : ℝ)
@[simp, grind =] theorem uniformBreakpoint_apply (J j : ℕ) :
    uniformBreakpoint J j = (j : ℝ) / (J : ℝ) := by rfl

/-- Product representation `uniformBreakpoint J j = j * meshStep J`. -/
theorem uniformBreakpoint_eq_mul_meshStep (J j : ℕ) :
    uniformBreakpoint J j = (j : ℝ) * meshStep J := by simp [div_eq_mul_inv]

/-- Left endpoint `uniformBreakpoint J 0 = 0`. -/
theorem uniformBreakpoint_zero (J : ℕ) : uniformBreakpoint J 0 = 0 := by simp

/-- Right endpoint `uniformBreakpoint J J = 1` for `1 ≤ J`. -/
theorem uniformBreakpoint_self {J : ℕ} (hJ : 1 ≤ J) : uniformBreakpoint J J = 1 := by
  rw [uniformBreakpoint_apply, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Strict monotonicity of `uniformBreakpoint J` for `1 ≤ J`. -/
theorem strictMono_uniformBreakpoint {J : ℕ} (hJ : 1 ≤ J) : StrictMono (uniformBreakpoint J) :=
  fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

/-- Range enclosure `uniformBreakpoint J j ∈ [0, 1]` for `1 ≤ J` and `j ≤ J`. -/
theorem uniformBreakpoint_mem_Icc {J : ℕ} (hJ : 1 ≤ J) {j : ℕ} (hj : j ≤ J) :
    uniformBreakpoint J j ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [uniformBreakpoint_apply]; positivity,
    uniformBreakpoint_self hJ ▸ (strictMono_uniformBreakpoint hJ).monotone hj⟩

/-- Uniformly refined degree-`1` open radial knot vector `Ξ₁^{h₁}`. -/
noncomputable def uniformRadialKnot (J₁ j : ℕ) : ℝ :=
  if j ≤ 1 then 0 else if J₁ + 1 ≤ j then 1 else uniformBreakpoint J₁ (j - 1)
@[simp, grind =] theorem uniformRadialKnot_apply (J₁ j : ℕ) : uniformRadialKnot J₁ j =
    if j ≤ 1 then 0 else if J₁ + 1 ≤ j then 1 else uniformBreakpoint J₁ (j - 1) := by rfl

/-- Reduction of `uniformRadialKnot` at `J₁ = 1` to `coarseKnot1`. -/
theorem uniformRadialKnot_one_eq_coarseKnot1 : uniformRadialKnot 1 = coarseKnot1 := by
  ext j; simp only [uniformRadialKnot_apply, coarseKnot1_apply]
  split_ifs <;> first | rfl | omega

/-- Monotonicity of `uniformRadialKnot J₁` for every `J₁ : ℕ`. -/
theorem monotone_uniformRadialKnot (J₁ : ℕ) : Monotone (uniformRadialKnot J₁) := by
  intro i j hij; simp only [uniformRadialKnot_apply, uniformBreakpoint_apply]
  split_ifs <;> try first | exact le_rfl | exact zero_le_one | omega | positivity
  · exact div_le_one_of_le₀ (by exact_mod_cast (by omega : i - 1 ≤ J₁)) (Nat.cast_nonneg J₁)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg J₁)

/-- Uniformly refined degree-`2` open angular knot vector `Ξ₂^{h₂}`. -/
noncomputable def uniformAngularKnot (J₂ i : ℕ) : ℝ :=
  if i ≤ 2 then 0 else if J₂ + 5 ≤ i then 1
  else ((i - 2 - (i - 2) / (J₂ / 4 + 1) : ℕ) : ℝ) / (J₂ : ℝ)
@[simp, grind =] theorem uniformAngularKnot_apply (J₂ i : ℕ) : uniformAngularKnot J₂ i =
    if i ≤ 2 then 0 else if J₂ + 5 ≤ i then 1
    else ((i - 2 - (i - 2) / (J₂ / 4 + 1) : ℕ) : ℝ) / (J₂ : ℝ) := by rfl

private lemma sub_div_succ_mono (d : ℕ) : Monotone (fun k : ℕ ↦ k - k / (d + 1)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_; have hd : 0 < d + 1 := by omega
  have := Nat.mod_lt k hd; have := Nat.div_add_mod k (d + 1)
  have : (k + 1) / (d + 1) < k / (d + 1) + 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)
  have := Nat.div_le_self k (d + 1); have := Nat.div_le_self (k + 1) (d + 1); omega

private lemma sub_div_le_of_lt_five {J₂ k : ℕ} (hk : k ≤ J₂ + 2) :
    k - k / (J₂ / 4 + 1) ≤ J₂ := by
  rcases Nat.eq_zero_or_pos (J₂ / 4) with hm | hm; · simp [hm]
  have h1 : 1 ≤ (J₂ + 1) / (J₂ / 4 + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2 : 2 ≤ (J₂ + 2) / (J₂ / 4 + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rcases (by omega : k ≤ J₂ ∨ k = J₂ + 1 ∨ k = J₂ + 2) with h | rfl | rfl <;>
    [exact (Nat.sub_le _ _).trans h; omega; omega]

/-- Monotonicity of `uniformAngularKnot J₂` for every `J₂ : ℕ`. -/
theorem monotone_uniformAngularKnot (J₂ : ℕ) : Monotone (uniformAngularKnot J₂) := by
  intro i j hij; simp only [uniformAngularKnot_apply]
  split_ifs <;> try first | exact le_rfl | exact zero_le_one | omega | positivity
  · exact div_le_one_of_le₀ (Nat.cast_le.mpr (sub_div_le_of_lt_five (by omega))) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (sub_div_succ_mono (J₂ / 4) (by omega))) (Nat.cast_nonneg J₂)

/-- Reduction of `uniformAngularKnot` at `J₂ = 4` to `coarseKnot2`. -/
theorem uniformAngularKnot_four_eq_coarseKnot2 : uniformAngularKnot 4 = coarseKnot2 := by
  ext i; by_cases hi : i < 9
  · interval_cases i <;> norm_num [uniformAngularKnot_apply, coarseKnot2_apply]
  · simp [uniformAngularKnot_apply, coarseKnot2_apply, show ¬ i ≤ 2 by omega,
      show ¬ i ≤ 4 by omega, show ¬ i ≤ 6 by omega, show ¬ i ≤ 8 by omega, not_lt.mp hi]

/-- Blockwise breakpoint identification for `uniformAngularKnot J₂` when `4 ∣ J₂`, `1 ≤ J₂`. -/
theorem uniformAngularKnot_block_eq {J₂ q r : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂)
    (hq : q ≤ 3) (hr : r ≤ J₂ / 4) :
    uniformAngularKnot J₂ (q * (J₂ / 4 + 1) + r + 2) =
      uniformBreakpoint J₂ (q * (J₂ / 4) + r) := by
  have hm4 := Nat.mul_div_cancel' hdiv
  by_cases h0 : q * (J₂ / 4 + 1) + r = 0
  · rw [show q * (J₂ / 4 + 1) + r + 2 = 2 by omega,
      show q * (J₂ / 4) + r = 0 by interval_cases q <;> omega]; simp
  by_cases htop : q = 3 ∧ r = J₂ / 4
  · obtain ⟨rfl, rfl⟩ := htop; rw [show 3 * (J₂ / 4 + 1) + J₂ / 4 + 2 = J₂ + 5 by omega,
      show 3 * (J₂ / 4) + J₂ / 4 = J₂ by omega, uniformBreakpoint_self hJ₂]
    simp [uniformAngularKnot_apply, show ¬ J₂ + 5 ≤ 2 by omega]
  have hlt : q * (J₂ / 4 + 1) + r < J₂ + 3 := by interval_cases q <;> omega
  have hd : (q * (J₂ / 4 + 1) + r) / (J₂ / 4 + 1) = q := by
    rw [mul_comm q, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_of_le hr),
      add_zero]
  rw [uniformAngularKnot_apply, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    Nat.add_sub_cancel, hd, uniformBreakpoint_apply]
  congr 2; interval_cases q <;> omega

/-- Clamping and interior knot multiplicities of `uniformAngularKnot J₂` when `4 ∣ J₂`, `1 ≤ J₂`. -/
theorem uniformAngularKnot_multiplicities {J₂ : ℕ} (hdiv : 4 ∣ J₂) (hJ₂ : 1 ≤ J₂) :
    (∀ i ≤ 2, uniformAngularKnot J₂ i = 0) ∧ 0 < uniformAngularKnot J₂ 3 ∧
    uniformAngularKnot J₂ (J₂ + 4) < 1 ∧ (∀ i, J₂ + 5 ≤ i → uniformAngularKnot J₂ i = 1) ∧
    (∀ q ∈ ({1, 2, 3} : Finset ℕ), uniformAngularKnot J₂ (q * (J₂ / 4 + 1)) < (q : ℝ) / 4 ∧
      uniformAngularKnot J₂ (q * (J₂ / 4 + 1) + 1) = (q : ℝ) / 4 ∧
      uniformAngularKnot J₂ (q * (J₂ / 4 + 1) + 2) = (q : ℝ) / 4 ∧
      (q : ℝ) / 4 < uniformAngularKnot J₂ (q * (J₂ / 4 + 1) + 3)) ∧
    (∀ (q : Fin 4) (r : ℕ), 1 ≤ r → r < J₂ / 4 →
    uniformAngularKnot J₂ (q.1 * (J₂ / 4 + 1) + r + 1) <
      uniformBreakpoint J₂ (q.1 * (J₂ / 4) + r) ∧
    uniformAngularKnot J₂ (q.1 * (J₂ / 4 + 1) + r + 2) =
      uniformBreakpoint J₂ (q.1 * (J₂ / 4) + r) ∧
    uniformBreakpoint J₂ (q.1 * (J₂ / 4) + r) <
      uniformAngularKnot J₂ (q.1 * (J₂ / 4 + 1) + r + 3)) := by
  have hm4 := Nat.mul_div_cancel' hdiv; have hm1 : 1 ≤ J₂ / 4 := by omega
  let bk {q r : ℕ} := uniformAngularKnot_block_eq (q := q) (r := r) hdiv hJ₂
  have hqv (q : ℕ) : uniformBreakpoint J₂ (q * (J₂ / 4)) = (q : ℝ) / 4 := by
    rw [uniformBreakpoint_apply, div_eq_div_iff (by positivity) (by norm_num),
      show (J₂ : ℝ) = 4 * ((J₂ / 4 : ℕ) : ℝ) by exact_mod_cast hm4.symm]; push_cast; ring
  refine ⟨fun i hi ↦ by simp [uniformAngularKnot_apply, hi], ?_, ?_,
    fun i hi ↦ by simp [uniformAngularKnot_apply, show ¬ i ≤ 2 by omega, hi], ?_, ?_⟩
  · have h := bk (q := 0) (r := 1) (by omega) hm1; simp only [zero_mul, zero_add] at h
    exact h ▸ uniformBreakpoint_zero J₂ ▸ strictMono_uniformBreakpoint hJ₂ zero_lt_one
  · have h := bk (q := 3) (r := J₂ / 4 - 1) (by omega) (by omega)
    rw [show 3 * (J₂ / 4 + 1) + (J₂ / 4 - 1) + 2 = J₂ + 4 by omega,
      show 3 * (J₂ / 4) + (J₂ / 4 - 1) = J₂ - 1 by omega] at h
    exact h ▸ uniformBreakpoint_self hJ₂ ▸ strictMono_uniformBreakpoint hJ₂ (by omega)
  · intro q hq; have hqb : 1 ≤ q ∧ q ≤ 3 := by fin_cases hq <;> decide
    have hqi : (q - 1) * (J₂ / 4 + 1) + (J₂ / 4 - 1) + 2 = q * (J₂ / 4 + 1) ∧
        (q - 1) * (J₂ / 4 + 1) + J₂ / 4 + 2 = q * (J₂ / 4 + 1) + 1 ∧
        (q - 1) * (J₂ / 4) + J₂ / 4 = q * (J₂ / 4) ∧
        (q - 1) * (J₂ / 4) + (J₂ / 4 - 1) < q * (J₂ / 4) := by
      fin_cases hq <;> exact ⟨by omega, by omega, by omega, by omega⟩
    have h0 := bk (q := q - 1) (r := J₂ / 4 - 1) (by omega) (by omega)
    have h1 := bk (q := q - 1) (r := J₂ / 4) (by omega) le_rfl
    have h2 := bk (q := q) (r := 0) hqb.2 (Nat.zero_le _)
    have h3 := bk (q := q) (r := 1) hqb.2 hm1
    rw [hqi.1] at h0; rw [hqi.2.1, hqi.2.2.1] at h1; simp only [add_zero] at h2
    rw [show q * (J₂ / 4 + 1) + 1 + 2 = q * (J₂ / 4 + 1) + 3 by omega] at h3
    exact ⟨h0 ▸ hqv q ▸ strictMono_uniformBreakpoint hJ₂ hqi.2.2.2, h1.trans (hqv q),
      h2.trans (hqv q), h3 ▸ hqv q ▸ strictMono_uniformBreakpoint hJ₂ (by omega)⟩
  · intro ⟨q, hq⟩ r hr1 hrm; dsimp only
    have h0 := bk (q := q) (r := r - 1) (by omega) (by omega)
    have h1 := bk (q := q) (r := r) (by omega) hrm.le
    have h2 := bk (q := q) (r := r + 1) (by omega) hrm
    rw [show q * (J₂ / 4 + 1) + (r - 1) + 2 = q * (J₂ / 4 + 1) + r + 1 by omega] at h0
    rw [show q * (J₂ / 4 + 1) + (r + 1) + 2 = q * (J₂ / 4 + 1) + r + 3 by omega] at h2
    exact ⟨h0 ▸ strictMono_uniformBreakpoint hJ₂ (by omega), h1,
      h2 ▸ strictMono_uniformBreakpoint hJ₂ (by omega)⟩

private lemma disjoint_Ioo_of_strictMono {f : ℕ → ℝ} (hf : StrictMono f) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (Ioo (f i) (f (i + 1))) (Ioo (f j) (f (j + 1))) := by
  rw [Set.disjoint_left]; intro x hx hy; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hx.2, hy.1, hf.monotone (Nat.succ_le_of_lt hlt)]
  · linarith [hy.2, hx.1, hf.monotone (Nat.succ_le_of_lt hgt)]

/-- Shared structural properties (nonemptiness, containment, disjointness, injectivity) for
sigma-indexed radial/angular meshes. -/
theorem sigmaMesh_properties {J₁ : ℕ} (M : Fin J₁ → ℕ) {f : ℕ → ℝ}
    (hf : 1 ≤ J₁ → 0 ≤ f 0 ∧ f J₁ ≤ 1 ∧ StrictMono f) :
    let P (idx : Σ i : Fin J₁, Fin (M i)) := Ioo (f idx.1.1) (f (idx.1.1 + 1)) ×ˢ
      Ioo (uniformBreakpoint (M idx.1) idx.2.1) (uniformBreakpoint (M idx.1) (idx.2.1 + 1))
    let K (idx : Σ i : Fin J₁, Fin (M i)) := diskParam '' P idx
    (∀ idx, (P idx).Nonempty ∧ (K idx).Nonempty ∧ P idx ⊆ paramUnitSquare ∧
      K idx ⊆ diskWithCrack) ∧ Pairwise (Disjoint on P) ∧ Pairwise (Disjoint on K) ∧
      Injective P ∧ Injective K := by
  intro P K
  have hcell : ∀ idx, (P idx).Nonempty ∧ (K idx).Nonempty ∧
      P idx ⊆ paramUnitSquare ∧ K idx ⊆ diskWithCrack := fun ⟨i₁, k⟩ ↦ by
    have ⟨hf0, hf1, hfm⟩ := hf (Nat.one_le_of_lt i₁.isLt); have hM := Nat.one_le_of_lt k.isLt
    have hne : (P ⟨i₁, k⟩).Nonempty := (nonempty_Ioo.mpr (hfm (Nat.lt_succ_self _))).prod
      (nonempty_Ioo.mpr (strictMono_uniformBreakpoint hM (Nat.lt_succ_self _)))
    have hsub : P ⟨i₁, k⟩ ⊆ paramUnitSquare := fun ζ hζ ↦
      ⟨⟨(hf0.trans (hfm.monotone (Nat.zero_le _))).trans_lt hζ.1.1,
        hζ.1.2.trans_le ((hfm.monotone i₁.isLt).trans hf1)⟩,
        ⟨(uniformBreakpoint_mem_Icc hM (Nat.le_of_lt k.isLt)).1.trans_lt hζ.2.1,
          hζ.2.2.trans_le (uniformBreakpoint_mem_Icc hM k.isLt).2⟩⟩
    refine ⟨hne, hne.image diskParam, hsub, ?_⟩; rintro _ ⟨ζ, hζ, rfl⟩
    exact (diskParam_mem_diskWithCrack_iff
      ⟨Ioo_subset_Icc_self (hsub hζ).1, Ioo_subset_Icc_self (hsub hζ).2⟩).mpr (hsub hζ)
  have hdP : Pairwise (Disjoint on P) := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ζ h₁ h₂; by_cases hi : i₁ = i₂
    · subst hi; exact Set.disjoint_left.mp (disjoint_Ioo_of_strictMono
        (strictMono_uniformBreakpoint (Nat.one_le_of_lt k₁.isLt))
        (Fin.val_ne_of_ne fun hk ↦ hne (congrArg (Sigma.mk i₁) hk))) h₁.2 h₂.2
    · exact Set.disjoint_left.mp (disjoint_Ioo_of_strictMono
        (hf (Nat.one_le_of_lt i₁.isLt)).2.2 (Fin.val_ne_of_ne hi)) h₁.1 h₂.1
  have hdK : Pairwise (Disjoint on K) := fun a b hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; rintro _ ⟨ζ₁, h₁, rfl⟩ ⟨ζ₂, h₂, heq⟩
    exact Set.disjoint_left.mp (hdP hne) h₁
      (injOn_diskParam_paramUnitSquare ((hcell a).2.2.1 h₁) ((hcell b).2.2.1 h₂) heq.symm ▸ h₂)
  exact ⟨hcell, hdP, hdK,
    fun a b h ↦ not_ne_iff.mp fun hn ↦ let ⟨ζ, hζ⟩ := (hcell a).1; (hdP hn).le_bot ⟨hζ, h ▸ hζ⟩,
    fun a b h ↦ not_ne_iff.mp fun hn ↦ let ⟨x, hx⟩ := (hcell a).2.1; (hdK hn).le_bot ⟨hx, h ▸ hx⟩⟩

private lemma prodMesh_props {J₁ J₂ : ℕ} {f : ℕ → ℝ}
    (hf : 1 ≤ J₁ → 0 ≤ f 0 ∧ f J₁ ≤ 1 ∧ StrictMono f) :
    let P (idx : Fin J₁ × Fin J₂) := Ioo (f idx.1.1) (f (idx.1.1 + 1)) ×ˢ
      Ioo (uniformBreakpoint J₂ idx.2.1) (uniformBreakpoint J₂ (idx.2.1 + 1))
    let K (idx : Fin J₁ × Fin J₂) := diskParam '' P idx
    (∀ idx, (P idx).Nonempty ∧ (K idx).Nonempty ∧ P idx ⊆ paramUnitSquare ∧
      K idx ⊆ diskWithCrack) ∧ Pairwise (Disjoint on P) ∧ Pairwise (Disjoint on K) ∧
      (Finset.univ.image P).card = J₁ * J₂ ∧ (Finset.univ.image K).card = J₁ * J₂ := by
  intro P K; have hs := sigmaMesh_properties (J₁ := J₁) (fun _ ↦ J₂) hf
  let e : Fin J₁ × Fin J₂ → Σ _ : Fin J₁, Fin J₂ := fun p ↦ ⟨p.1, p.2⟩
  have he : Injective e := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Sigma.mk.inj h).1 (eq_of_heq (Sigma.mk.inj h).2)
  have hinjP : Injective P := hs.2.2.2.1.comp he; have hinjK : Injective K := hs.2.2.2.2.comp he
  exact ⟨fun p ↦ hs.1 (e p), fun a b hne ↦ hs.2.1 (he.ne hne), fun a b hne ↦ hs.2.2.1 (he.ne hne),
    by rw [Finset.card_image_of_injective _ hinjP]; simp,
    by rw [Finset.card_image_of_injective _ hinjK]; simp⟩

/-- Uniformly refined parametric Bézier element `Q_{(j₁, j₂)}` (eq. (4.8)). -/
noncomputable def uniformParamCell (J₁ J₂ : ℕ) (idx : Fin J₁ × Fin J₂) : Set (ℝ × ℝ) :=
  Ioo (uniformBreakpoint J₁ idx.1.1) (uniformBreakpoint J₁ (idx.1.1 + 1)) ×ˢ
    Ioo (uniformBreakpoint J₂ idx.2.1) (uniformBreakpoint J₂ (idx.2.1 + 1))
@[simp, grind =] theorem mem_uniformParamCell_iff (J₁ J₂ : ℕ) (idx : Fin J₁ × Fin J₂)
    (ζ : ℝ × ℝ) : ζ ∈ uniformParamCell J₁ J₂ idx ↔
      ζ.1 ∈ Ioo (uniformBreakpoint J₁ idx.1.1) (uniformBreakpoint J₁ (idx.1.1 + 1)) ∧
        ζ.2 ∈ Ioo (uniformBreakpoint J₂ idx.2.1) (uniformBreakpoint J₂ (idx.2.1 + 1)) := by rfl

/-- Uniformly refined physical Bézier element `K_{(j₁, j₂)} = F(Q_{(j₁, j₂)})`. -/
noncomputable def uniformPhysCell (J₁ J₂ : ℕ) (idx : Fin J₁ × Fin J₂) :
    Set (EuclideanSpace ℝ (Fin 2)) := diskParam '' uniformParamCell J₁ J₂ idx
@[simp, grind =] theorem uniformPhysCell_apply (J₁ J₂ : ℕ) (idx : Fin J₁ × Fin J₂) :
    uniformPhysCell J₁ J₂ idx = diskParam '' uniformParamCell J₁ J₂ idx := by rfl

/-- Nonemptiness, domain containment, disjointness, and cardinality `J₁ * J₂` of uniform meshes. -/
theorem uniformMesh_properties (J₁ J₂ : ℕ) :
    (∀ idx : Fin J₁ × Fin J₂,
      (uniformParamCell J₁ J₂ idx).Nonempty ∧ (uniformPhysCell J₁ J₂ idx).Nonempty ∧
      uniformParamCell J₁ J₂ idx ⊆ paramUnitSquare ∧ uniformPhysCell J₁ J₂ idx ⊆ diskWithCrack) ∧
    Pairwise (Disjoint on uniformParamCell J₁ J₂) ∧ Pairwise (Disjoint on uniformPhysCell J₁ J₂) ∧
    (Finset.univ.image (uniformParamCell J₁ J₂)).card = J₁ * J₂ ∧
    (Finset.univ.image (uniformPhysCell J₁ J₂)).card = J₁ * J₂ :=
  prodMesh_props fun h1 ↦ ⟨by simp, (uniformBreakpoint_self h1).le, strictMono_uniformBreakpoint h1⟩

/-- Unique coarse cell containing a uniform cell when `4 ∣ J₂` (`q = ⌊4 j₂ / J₂⌋`). -/
theorem existsUnique_coarseMesh_superset_uniformCell {J₁ J₂ : ℕ} (hdiv : 4 ∣ J₂)
    (idx : Fin J₁ × Fin J₂) : ∃! q : Fin 4, uniformParamCell J₁ J₂ idx ⊆ coarseParamMesh q ∧
      uniformPhysCell J₁ J₂ idx ⊆ coarsePhysMesh q := by
  have hm4 := Nat.mul_div_cancel' hdiv; have hmpos : 0 < J₂ / 4 := by have := idx.2.isLt; omega
  have hJpos : (0 : ℝ) < (J₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let q₀ : Fin 4 := ⟨idx.2.1 / (J₂ / 4), (Nat.div_lt_iff_lt_mul hmpos).mpr (by omega)⟩
  have hsub : uniformParamCell J₁ J₂ idx ⊆ coarseParamMesh q₀ := fun ζ hζ ↦ by
    have hp := ((uniformMesh_properties J₁ J₂).1 idx).2.2.1 hζ
    rw [mem_uniformParamCell_iff] at hζ; rw [mem_coarseParamMesh_iff]
    have hJeq : (J₂ : ℝ) = 4 * ((J₂ / 4 : ℕ) : ℝ) := by exact_mod_cast hm4.symm
    have hlo : (q₀ : ℝ) / 4 ≤ uniformBreakpoint J₂ idx.2.1 := by
      rw [uniformBreakpoint_apply, div_le_div_iff₀ (by norm_num) hJpos, hJeq]
      linarith [show (q₀.1 : ℝ) * (J₂ / 4 : ℕ) ≤ idx.2.1 by exact_mod_cast Nat.div_mul_le_self _ _]
    have hhi : uniformBreakpoint J₂ (idx.2.1 + 1) ≤ ((q₀ : ℝ) + 1) / 4 := by
      rw [uniformBreakpoint_apply, div_le_div_iff₀ hJpos (by norm_num), hJeq]
      have hlt_m := (Nat.div_lt_iff_lt_mul hmpos).mp (lt_add_one q₀.1)
      have : (idx.2.1 : ℝ) + 1 ≤ ((q₀.1 : ℝ) + 1) * (J₂ / 4 : ℕ) := by exact_mod_cast (by omega)
      push_cast; linarith
    exact ⟨hp.1, ⟨hlo.trans_lt hζ.2.1, hζ.2.2.trans_le hhi⟩⟩
  refine ⟨q₀, ⟨hsub, diskParam_image_coarseParamMesh q₀ ▸ Set.image_mono hsub⟩, ?_⟩
  rintro q' ⟨hs', _⟩; obtain ⟨ζ, hζ⟩ := ((uniformMesh_properties J₁ J₂).1 idx).1
  have h1 := (mem_coarseParamMesh_iff q₀ ζ).mp (hsub hζ)
  have h2 := (mem_coarseParamMesh_iff q' ζ).mp (hs' hζ)
  have : q'.1 < q₀.1 + 1 := by exact_mod_cast (by linarith [h2.2.1, h1.2.2] : (q' : ℝ) < q₀ + 1)
  have : q₀.1 < q'.1 + 1 := by exact_mod_cast (by linarith [h1.2.1, h2.2.2] : (q₀ : ℝ) < q' + 1)
  exact Fin.ext (by omega)

/-! ### 2. Graded Radial Knot Vectors and Bézier Meshes -/

/-- Graded radial breakpoint `ζ_{1, j}^μ = (j / J₁)^{1 / μ}` (`0 ≤ j ≤ J₁`, eq. (4.10)). -/
noncomputable def gradedBreakpoint (J₁ : ℕ) (μ : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) / (J₁ : ℝ)) ^ (1 / μ)
@[simp, grind =] theorem gradedBreakpoint_apply (J₁ : ℕ) (μ : ℝ) (j : ℕ) :
    gradedBreakpoint J₁ μ j = ((j : ℝ) / (J₁ : ℝ)) ^ (1 / μ) := by rfl

/-- Graded degree-`1` open radial knot vector `Ξ₁^{h₁, μ}` (eq. (4.9)). -/
noncomputable def gradedRadialKnot (J₁ : ℕ) (μ : ℝ) (j : ℕ) : ℝ :=
  if j ≤ 1 then 0 else if J₁ + 1 ≤ j then 1 else gradedBreakpoint J₁ μ (j - 1)
@[simp, grind =] theorem gradedRadialKnot_apply (J₁ : ℕ) (μ : ℝ) (j : ℕ) : gradedRadialKnot J₁ μ j =
    if j ≤ 1 then 0 else if J₁ + 1 ≤ j then 1 else gradedBreakpoint J₁ μ (j - 1) := by rfl

/-- Left endpoint `gradedBreakpoint J₁ μ 0 = 0` when `0 < μ`. -/
theorem gradedBreakpoint_zero {J₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) : gradedBreakpoint J₁ μ 0 = 0 := by
  rw [gradedBreakpoint_apply, Nat.cast_zero, zero_div, Real.zero_rpow (one_div_ne_zero hμ.ne')]

/-- Right endpoint `gradedBreakpoint J₁ μ J₁ = 1` when `1 ≤ J₁`. -/
theorem gradedBreakpoint_self {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) (μ : ℝ) :
    gradedBreakpoint J₁ μ J₁ = 1 := by
  rw [gradedBreakpoint_apply, div_self (Nat.cast_ne_zero.mpr (by omega)), Real.one_rpow]

/-- Strict monotonicity of `gradedBreakpoint J₁ μ` when `1 ≤ J₁` and `0 < μ`. -/
theorem strictMono_gradedBreakpoint {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ) :
    StrictMono (gradedBreakpoint J₁ μ) := fun _ _ hij ↦
  Real.rpow_lt_rpow (by positivity) (strictMono_uniformBreakpoint hJ₁ hij) (one_div_pos.mpr hμ)

/-- Strict monotonicity of `gradedBreakpoint J₁ μ` on `{0, ..., J₁}`. -/
theorem strictMonoOn_gradedBreakpoint {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (gradedBreakpoint J₁ μ) (Iic J₁) :=
  (strictMono_gradedBreakpoint hJ₁ hμ).strictMonoOn _

/-- Range enclosure `gradedBreakpoint J₁ μ j ∈ [0, 1]` for `1 ≤ J₁`, `0 < μ`, and `j ≤ J₁`. -/
theorem gradedBreakpoint_mem_Icc {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ)
    {j : ℕ} (hj : j ≤ J₁) : gradedBreakpoint J₁ μ j ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [gradedBreakpoint_apply]; positivity,
    gradedBreakpoint_self hJ₁ μ ▸ (strictMono_gradedBreakpoint hJ₁ hμ).monotone hj⟩

/-- Monotonicity of `gradedRadialKnot J₁ μ` when `1 ≤ J₁` and `0 < μ`. -/
theorem monotone_gradedRadialKnot {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ) :
    Monotone (gradedRadialKnot J₁ μ) := by
  intro i j hij; simp only [gradedRadialKnot_apply]
  split_ifs <;> try first | exact le_rfl | exact zero_le_one | omega
  · exact (gradedBreakpoint_mem_Icc hJ₁ hμ (by omega)).1
  · exact (gradedBreakpoint_mem_Icc hJ₁ hμ (by omega)).2
  · exact (strictMono_gradedBreakpoint hJ₁ hμ).monotone (by omega)

/-- Reduction of `gradedBreakpoint` at `μ = 1` to `uniformBreakpoint`. -/
theorem gradedBreakpoint_one (J₁ : ℕ) : gradedBreakpoint J₁ 1 = uniformBreakpoint J₁ := by
  ext j; simp [gradedBreakpoint_apply, uniformBreakpoint_apply]

/-- Reduction of `gradedRadialKnot` at `μ = 1` to `uniformRadialKnot`. -/
theorem gradedRadialKnot_one (J₁ : ℕ) : gradedRadialKnot J₁ 1 = uniformRadialKnot J₁ := by
  ext j; simp [gradedRadialKnot_apply, uniformRadialKnot_apply]

/-- Strict concentration `gradedBreakpoint J₁ μ j < uniformBreakpoint J₁ j` (`0 < μ < 1`). -/
theorem gradedBreakpoint_lt_uniformBreakpoint {J₁ : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {j : ℕ} (hj0 : 1 ≤ j) (hj1 : j < J₁) : gradedBreakpoint J₁ μ j < uniformBreakpoint J₁ j := by
  obtain ⟨hj_pos, hJ_pos⟩ : 0 < j ∧ 0 < J₁ := ⟨by omega, by omega⟩
  simpa [gradedBreakpoint_apply, uniformBreakpoint_apply] using
    Real.rpow_lt_rpow_of_exponent_gt (by positivity : 0 < (j : ℝ) / (J₁ : ℝ))
      ((div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hj1)) ((one_lt_div hμ0).mpr hμ1)

/-- Graded parametric Bézier element `Q_{(j₁, j₂)}^μ`. -/
noncomputable def gradedParamCell (J₁ J₂ : ℕ) (μ : ℝ) (idx : Fin J₁ × Fin J₂) : Set (ℝ × ℝ) :=
  Ioo (gradedBreakpoint J₁ μ idx.1.1) (gradedBreakpoint J₁ μ (idx.1.1 + 1)) ×ˢ
    Ioo (uniformBreakpoint J₂ idx.2.1) (uniformBreakpoint J₂ (idx.2.1 + 1))
@[simp, grind =] theorem gradedParamCell_apply (J₁ J₂ : ℕ) (μ : ℝ) (idx : Fin J₁ × Fin J₂) :
    gradedParamCell J₁ J₂ μ idx =
      Ioo (gradedBreakpoint J₁ μ idx.1.1) (gradedBreakpoint J₁ μ (idx.1.1 + 1)) ×ˢ
        Ioo (uniformBreakpoint J₂ idx.2.1) (uniformBreakpoint J₂ (idx.2.1 + 1)) := by rfl

/-- Graded physical Bézier element `K_{(j₁, j₂)}^μ = F(Q_{(j₁, j₂)}^μ)`. -/
noncomputable def gradedPhysCell (J₁ J₂ : ℕ) (μ : ℝ) (idx : Fin J₁ × Fin J₂) :
    Set (EuclideanSpace ℝ (Fin 2)) := diskParam '' gradedParamCell J₁ J₂ μ idx
@[simp, grind =] theorem gradedPhysCell_apply (J₁ J₂ : ℕ) (μ : ℝ) (idx : Fin J₁ × Fin J₂) :
    gradedPhysCell J₁ J₂ μ idx = diskParam '' gradedParamCell J₁ J₂ μ idx := by rfl

/-- Reduction of `gradedParamCell` and `gradedPhysCell` at `μ = 1` to the uniform meshes. -/
theorem gradedCell_one_eq_uniformCell (J₁ J₂ : ℕ) :
    gradedParamCell J₁ J₂ 1 = uniformParamCell J₁ J₂ ∧
      gradedPhysCell J₁ J₂ 1 = uniformPhysCell J₁ J₂ :=
  ⟨by ext idx ζ; simp [gradedParamCell, uniformParamCell],
    by ext idx x; simp [gradedPhysCell, uniformPhysCell, gradedParamCell, uniformParamCell]⟩

/-- Mesh-validity triple for `gradedBreakpoint J₁ μ` when `1 ≤ J₁` and `0 < μ`. -/
theorem gradedBreakpoint_meshCond {J₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) (h1 : 1 ≤ J₁) :
    0 ≤ gradedBreakpoint J₁ μ 0 ∧ gradedBreakpoint J₁ μ J₁ ≤ 1 ∧
      StrictMono (gradedBreakpoint J₁ μ) :=
  ⟨(gradedBreakpoint_zero hμ).ge, (gradedBreakpoint_self h1 μ).le,
    strictMono_gradedBreakpoint h1 hμ⟩

/-- Nonemptiness, containment, disjointness, cardinality, and polar form of graded meshes. -/
theorem gradedMesh_properties {J₁ J₂ : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    (∀ idx : Fin J₁ × Fin J₂,
      (gradedParamCell J₁ J₂ μ idx).Nonempty ∧ (gradedPhysCell J₁ J₂ μ idx).Nonempty ∧
      gradedParamCell J₁ J₂ μ idx ⊆ paramUnitSquare ∧ gradedPhysCell J₁ J₂ μ idx ⊆ diskWithCrack) ∧
    Pairwise (Disjoint on gradedParamCell J₁ J₂ μ) ∧ Pairwise (Disjoint on gradedPhysCell J₁ J₂ μ) ∧
    (Finset.univ.image (gradedParamCell J₁ J₂ μ)).card = J₁ * J₂ ∧
    (Finset.univ.image (gradedPhysCell J₁ J₂ μ)).card = J₁ * J₂ ∧
    (∀ idx : Fin J₁ × Fin J₂, gradedPhysCell J₁ J₂ μ idx =
      polarParam '' (Ioo (gradedBreakpoint J₁ μ idx.1.1) (gradedBreakpoint J₁ μ (idx.1.1 + 1)) ×ˢ
        Ioo (nurbsPolarAngle (uniformBreakpoint J₂ idx.2.1))
          (nurbsPolarAngle (uniformBreakpoint J₂ (idx.2.1 + 1))))) := by
  have hc := prodMesh_props (J₁ := J₁) (J₂ := J₂) (gradedBreakpoint_meshCond hμ)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, fun idx ↦ ?_⟩
  have h1 := Nat.one_le_of_lt idx.1.isLt; have h2 := Nat.one_le_of_lt idx.2.isLt
  exact diskParam_image_rect_eq_polar (gradedBreakpoint_mem_Icc h1 hμ (Nat.le_of_lt idx.1.isLt)).1
    (gradedBreakpoint_mem_Icc h1 hμ idx.1.isLt).2
    (uniformBreakpoint_mem_Icc h2 (Nat.le_of_lt idx.2.isLt))
    (uniformBreakpoint_mem_Icc h2 idx.2.isLt)

end Papers.arxiv_2402_16589

end
