module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.SimonsMilman
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2404_01733.Basic
import Mathlib.Order.Zorn

/-!
# Extreme Points of the Dual Unit Ball $B(X_{\mathcal{F}}^*)$

This module formalizes Section 2.B of *The zoo of combinatorial Banach spaces*
(`arXiv:2404.01733`), characterizing the dual space $X_{\mathcal{F}}^*$ as a solid sequence space,
constructing the signed-indicator norming families $W(\mathcal{H}) \subseteq B(X_{\mathcal{F}}^*)$,
comparing the weak$^*$ and coordinatewise product topologies on $W(\mathcal{H})$, and proving the
combinatorial characterization
$\mathrm{Ext}(B(X_{\mathcal{F}}^*)) = W(\max(\overline{\mathcal{F}}))$ under standard Lean axioms
over an arbitrary index type $\Omega$.

## Main declarations

- `Papers.arxiv_2404_01733.dualToSeq`, `Papers.arxiv_2404_01733.dualToSeq_injective`,
  `Papers.arxiv_2404_01733.hasSum_dual_pairing`,
  `Papers.arxiv_2404_01733.existsUnique_dual_of_abs_le`: sequence identification and solid
  lattice domination in $X_{\mathcal{F}}^*$.
- `Papers.arxiv_2404_01733.dualOfBoundedSupport`, `Papers.arxiv_2404_01733.signedFunc`,
  `Papers.arxiv_2404_01733.WSet`, `Papers.arxiv_2404_01733.WSet_norming`,
  `Papers.arxiv_2404_01733.WSet_maxSubsets_norming`: signed-support functionals and norming sets
  $W(\mathcal{H}) \subseteq B(X_{\mathcal{F}}^*)$.
- `Papers.arxiv_2404_01733.signedSeqSet`,
  `Papers.arxiv_2404_01733.wSetHomeomorphSignedSeqSet`,
  `Papers.arxiv_2404_01733.isCompact_toWeakDual_WSet_iff_isCantorCompact`,
  `Papers.arxiv_2404_01733.CombSpace.toContinuousMapWSetLI`: weak$^*$--product homeomorphism on
  $W(\mathcal{H})$, compactness equivalence with $\mathcal{H} \subseteq \mathcal{P}(\Omega)$, and
  linear isometric embedding $X_{\mathcal{F}} \hookrightarrow C(W(\overline{\mathcal{F}}), w^*)$.
- `Papers.arxiv_2404_01733.exists_subset_maxSubsets_cantorClosure`,
  `Papers.arxiv_2404_01733.extremePoints_closedBall_dual_eq`: maximal supports in
  $\overline{\mathcal{F}}$ and characterization of $\mathrm{Ext}(B(X_{\mathcal{F}}^*))$.

## Source correspondence

- `ZOO-fin.tex`, lines 275–315 (`\label{extreme}`,
  Proposition 2.4 `\label{extremedual}`, `arXiv:2404.01733`).

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### 1. Sequence representation and solid lattice domination in $X_{\mathcal{F}}^*$ -/

section DualSequence

variable {Ω : Type*}

private theorem cantorClosure_subset_mem {𝒞 : Set (Set Ω)} [h𝒞 : IsHereditary 𝒞]
    {E A : Set Ω} (hEA : E ⊆ A) (hA : A ∈ cantorClosure 𝒞) : E ∈ cantorClosure 𝒞 := by
  rw [mem_cantorClosure_iff_finset] at hA ⊢
  intro I
  obtain ⟨C, hC, hCA⟩ := hA I
  refine ⟨C \ ((I : Set Ω) \ E), h𝒞.subset_mem sdiff_subset hC, fun k hk ↦ ?_⟩
  exact ⟨fun hk' ↦ by_contra fun hkE ↦ hk'.2 ⟨hk, hkE⟩,
    fun hkE ↦ ⟨(hCA k hk).mpr (hEA hkE), fun h ↦ h.2 hkE⟩⟩

/-- Finite-set $\ell_1$-estimate bounded by the combinatorial norm on $X_{\mathcal{F}}$. -/
theorem CombSpace.sum_abs_le_norm (ℱ : Set (Set Ω)) [hℱ : IsFHC ℱ] (x : CombSpace ℱ)
    {F : Finset Ω} (hF : (F : Set Ω) ∈ ℱ) : ∑ k ∈ F, |x k| ≤ ‖x‖ := by
  have hle : ENNReal.ofReal (∑ k ∈ F, |x k|) ≤ combENorm ℱ x := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ hℱ.finite hG)]
    exact le_iSup₂_of_le F hF le_rfl
  rwa [← CombSpace.ofReal_norm ℱ x, ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)] at hle

/-- Coordinate sequence $(f(e_k))_{k \in \Omega}$ representing a continuous linear functional
$f \in X_{\mathcal{F}}^*$. -/
def dualToSeq (ℱ : Set (Set Ω)) [IsFHC ℱ] (f : StrongDual ℝ (CombSpace ℱ)) : Ω → ℝ :=
  fun k ↦ f (CombSpace.basisVec ℱ k)

theorem dualToSeq_def (ℱ : Set (Set Ω)) [IsFHC ℱ] (f : StrongDual ℝ (CombSpace ℱ)) :
    dualToSeq ℱ f = fun k ↦ f (CombSpace.basisVec ℱ k) := by
  rfl

theorem dualToSeq_apply (ℱ : Set (Set Ω)) [IsFHC ℱ] (f : StrongDual ℝ (CombSpace ℱ)) (k : Ω) :
    dualToSeq ℱ f k = f (CombSpace.basisVec ℱ k) := by
  rfl

@[simp]
theorem dualToSeq_zero (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    dualToSeq ℱ (0 : StrongDual ℝ (CombSpace ℱ)) = 0 := by ext k; simp [dualToSeq_apply]

@[simp]
theorem dualToSeq_add (ℱ : Set (Set Ω)) [IsFHC ℱ] (f g : StrongDual ℝ (CombSpace ℱ)) :
    dualToSeq ℱ (f + g) = dualToSeq ℱ f + dualToSeq ℱ g := by ext k; simp [dualToSeq_apply]

@[simp]
theorem dualToSeq_neg (ℱ : Set (Set Ω)) [IsFHC ℱ] (f : StrongDual ℝ (CombSpace ℱ)) :
    dualToSeq ℱ (-f) = -dualToSeq ℱ f := by ext k; simp [dualToSeq_apply]

@[simp]
theorem dualToSeq_sub (ℱ : Set (Set Ω)) [IsFHC ℱ] (f g : StrongDual ℝ (CombSpace ℱ)) :
    dualToSeq ℱ (f - g) = dualToSeq ℱ f - dualToSeq ℱ g := by ext k; simp [dualToSeq_apply]

@[simp]
theorem dualToSeq_smul (ℱ : Set (Set Ω)) [IsFHC ℱ] (c : ℝ) (f : StrongDual ℝ (CombSpace ℱ)) :
    dualToSeq ℱ (c • f) = c • dualToSeq ℱ f := by ext k; simp [dualToSeq_apply]

@[simp]
theorem dualToSeq_coordCLM_same (ℱ : Set (Set Ω)) [IsFHC ℱ] (k : Ω) :
    dualToSeq ℱ (CombSpace.coordCLM ℱ k) k = 1 := by simp [dualToSeq_apply]

/-- Off-diagonal vanishing of `dualToSeq` on a coordinate functional $e_k^*$. -/
theorem dualToSeq_coordCLM_of_ne (ℱ : Set (Set Ω)) [IsFHC ℱ] {k j : Ω} (h : j ≠ k) :
    dualToSeq ℱ (CombSpace.coordCLM ℱ k) j = 0 := by
  simp [dualToSeq_apply, CombSpace.basisVec_apply_of_ne ℱ h.symm]

/-- Unconditional series expansion $f(x) = \sum_{k \in \Omega} f(e_k)\, x(k)$ for every
$f \in X_{\mathcal{F}}^*$ and $x \in X_{\mathcal{F}}$. -/
theorem hasSum_dual_pairing (ℱ : Set (Set Ω)) [IsFHC ℱ] (f : StrongDual ℝ (CombSpace ℱ))
    (x : CombSpace ℱ) : HasSum (fun k ↦ dualToSeq ℱ f k * x k) (f x) := by
  rw [HasSum, SummationFilter.unconditional_filter]
  refine ((f.continuous.tendsto x).comp (CombSpace.tendsto_projCLM_finset ℱ x)).congr fun E ↦ ?_
  simp only [Function.comp_apply, CombSpace.projCLM_finset_eq_sum, map_sum, map_smul,
    smul_eq_mul, ← dualToSeq_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (x k) _

/-- Series evaluation $\sum'_{k \in \Omega} f(e_k)\, x(k) = f(x)$ on $X_{\mathcal{F}}$. -/
theorem tsum_dual_pairing (ℱ : Set (Set Ω)) [IsFHC ℱ] (f : StrongDual ℝ (CombSpace ℱ))
    (x : CombSpace ℱ) : (∑' k : Ω, dualToSeq ℱ f k * x k) = f x :=
  (hasSum_dual_pairing ℱ f x).tsum_eq

/-- Every functional $f \in X_{\mathcal{F}}^*$ is uniquely determined by its coordinate sequence
$(f(e_k))_{k \in \Omega}$. -/
theorem dualToSeq_injective (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    Function.Injective (dualToSeq ℱ) := fun f g hfg ↦ by
  ext x
  exact (hasSum_dual_pairing ℱ f x).unique (hfg ▸ hasSum_dual_pairing ℱ g x)

/-- Coordinatewise bound $|f(e_k)| \le \|f\|$ for $f \in X_{\mathcal{F}}^*$. -/
theorem abs_dualToSeq_le_norm (ℱ : Set (Set Ω)) [IsFHC ℱ] (f : StrongDual ℝ (CombSpace ℱ))
    (k : Ω) : |dualToSeq ℱ f k| ≤ ‖f‖ := by
  simpa [dualToSeq_apply, Real.norm_eq_abs] using f.le_opNorm (CombSpace.basisVec ℱ k)

/-- Coordinatewise bound $|f(e_k)| \le 1$ for $f \in B(X_{\mathcal{F}}^*)$. -/
theorem abs_dualToSeq_le_one_of_mem_closedBall (ℱ : Set (Set Ω)) [IsFHC ℱ]
    {f : StrongDual ℝ (CombSpace ℱ)}
    (hf : f ∈ Metric.closedBall (0 : StrongDual ℝ (CombSpace ℱ)) 1) (k : Ω) :
    |dualToSeq ℱ f k| ≤ 1 :=
  (abs_dualToSeq_le_norm ℱ f k).trans (mem_closedBall_zero_iff.mp hf)

private theorem summable_pairing_of_sum_abs_le {ℱ : Set (Set Ω)} [IsFHC ℱ] {β : Ω → ℝ} {M : ℝ}
    (hbound : ∀ (x : CombSpace ℱ) (E : Finset Ω), ∑ k ∈ E, |β k * x k| ≤ M * ‖x‖)
    (x : CombSpace ℱ) : Summable (fun k ↦ β k * x k) :=
  Summable.of_abs <| summable_of_sum_le (fun _ ↦ abs_nonneg _) (hbound x)

private def mkDualOfSumBound (ℱ : Set (Set Ω)) [IsFHC ℱ] (β : Ω → ℝ) (M : ℝ)
    (hbound : ∀ (x : CombSpace ℱ) (E : Finset Ω), ∑ k ∈ E, |β k * x k| ≤ M * ‖x‖) :
    StrongDual ℝ (CombSpace ℱ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : Ω, β k * x k
      map_add' := fun x y ↦ by
        simp only [CombSpace.add_apply, mul_add]
        exact (summable_pairing_of_sum_abs_le hbound x).tsum_add
          (summable_pairing_of_sum_abs_le hbound y)
      map_smul' := fun c x ↦ by
        simp only [CombSpace.smul_apply, RingHom.id_apply, smul_eq_mul]
        have heq : (fun k : Ω ↦ β k * (c * x k)) = fun k ↦ c * (β k * x k) := by ext k; ring
        rw [heq, tsum_mul_left] }
    M
    fun x ↦ by
      have hsum_abs : Summable (fun k : Ω ↦ ‖β k * x k‖) := by
        simpa only [Real.norm_eq_abs] using summable_of_sum_le (fun _ ↦ abs_nonneg _) (hbound x)
      exact (norm_tsum_le_tsum_norm hsum_abs).trans
        (by simpa only [Real.norm_eq_abs] using
          Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (hbound x))

private theorem hasSum_mkDualOfSumBound {ℱ : Set (Set Ω)} [IsFHC ℱ] {β : Ω → ℝ} {M : ℝ}
    (hbound : ∀ (x : CombSpace ℱ) (E : Finset Ω), ∑ k ∈ E, |β k * x k| ≤ M * ‖x‖)
    (x : CombSpace ℱ) :
    HasSum (fun k ↦ β k * x k) (mkDualOfSumBound ℱ β M hbound x) :=
  (summable_pairing_of_sum_abs_le hbound x).hasSum

private theorem dualToSeq_mkDualOfSumBound {ℱ : Set (Set Ω)} [IsFHC ℱ] {β : Ω → ℝ} {M : ℝ}
    (hbound : ∀ (x : CombSpace ℱ) (E : Finset Ω), ∑ k ∈ E, |β k * x k| ≤ M * ‖x‖) :
    dualToSeq ℱ (mkDualOfSumBound ℱ β M hbound) = β := by
  ext k
  change (∑' j : Ω, β j * CombSpace.basisVec ℱ k j) = β k
  rw [tsum_eq_single k (fun j hjk ↦ by simp [CombSpace.basisVec_apply_of_ne ℱ hjk])]
  simp

private theorem norm_mkDualOfSumBound_le {ℱ : Set (Set Ω)} [IsFHC ℱ] {β : Ω → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ (x : CombSpace ℱ) (E : Finset Ω), ∑ k ∈ E, |β k * x k| ≤ M * ‖x‖) :
    ‖mkDualOfSumBound ℱ β M hbound‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-- Solid lattice domination in $X_{\mathcal{F}}^*$: if $|\beta(k)| \le |f(e_k)|$ for all
$k \in \Omega$, then $\beta$ defines a unique continuous linear functional $g \in X_{\mathcal{F}}^*$
with $\|g\| \le \|f\|$. -/
theorem existsUnique_dual_of_abs_le (ℱ : Set (Set Ω)) [IsFHC ℱ]
    (f : StrongDual ℝ (CombSpace ℱ)) (β : Ω → ℝ) (hβ : ∀ k, |β k| ≤ |dualToSeq ℱ f k|) :
    ∃! g : StrongDual ℝ (CombSpace ℱ),
      dualToSeq ℱ g = β ∧ (∀ x : CombSpace ℱ, HasSum (fun k ↦ β k * x k) (g x)) ∧
        ‖g‖ ≤ ‖f‖ := by
  have hbound : ∀ (x : CombSpace ℱ) (E : Finset Ω), ∑ k ∈ E, |β k * x k| ≤ ‖f‖ * ‖x‖ := by
    classical
    intro x E
    let s : Ω → ℝ := fun k ↦ if 0 ≤ dualToSeq ℱ f k then 1 else -1
    let y : CombSpace ℱ := ∑ k ∈ E, (s k * |x k|) • CombSpace.basisVec ℱ k
    have hy_norm : ‖y‖ ≤ ‖x‖ := by
      rw [CombSpace.norm_def, CombSpace.norm_def]
      refine ENNReal.toReal_mono x.combENorm_ne_top (combENorm_mono_pointwise ℱ fun j ↦ ?_)
      simp only [y, CombSpace.sum_apply, CombSpace.smul_apply]
      by_cases hj : j ∈ E
      · rw [Finset.sum_eq_single j
          (fun k _ hkj ↦ by simp [CombSpace.basisVec_apply_of_ne ℱ hkj.symm])
          (fun hj' ↦ absurd hj hj')]
        have hs : |s j| = 1 := by simp only [s]; split_ifs <;> simp
        simp [abs_mul, hs]
      · rw [Finset.sum_eq_zero fun k hk ↦ by
          simp [CombSpace.basisVec_apply_of_ne ℱ (fun h : j = k ↦ hj (h ▸ hk))]]
        simp
    have hfy : f y = ∑ k ∈ E, |dualToSeq ℱ f k| * |x k| := by
      simp only [y, map_sum, map_smul, smul_eq_mul, ← dualToSeq_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsk : s k * dualToSeq ℱ f k = |dualToSeq ℱ f k| := by
        simp only [s]; split_ifs with hk
        · rw [one_mul, abs_of_nonneg hk]
        · rw [abs_of_neg (not_le.mp hk)]; ring
      linear_combination |x k| * hsk
    have hfy_le : |f y| ≤ ‖f‖ * ‖y‖ := by simpa [Real.norm_eq_abs] using f.le_opNorm y
    calc ∑ k ∈ E, |β k * x k|
        = ∑ k ∈ E, |β k| * |x k| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ k ∈ E, |dualToSeq ℱ f k| * |x k| :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hβ k) (abs_nonneg _)
      _ = f y := hfy.symm
      _ ≤ ‖f‖ * ‖x‖ :=
          (le_abs_self _).trans (hfy_le.trans (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg f)))
  refine ⟨mkDualOfSumBound ℱ β ‖f‖ hbound, ⟨dualToSeq_mkDualOfSumBound hbound,
    hasSum_mkDualOfSumBound hbound, norm_mkDualOfSumBound_le (norm_nonneg f) hbound⟩,
    fun g' hg' ↦ dualToSeq_injective ℱ (hg'.1.trans (dualToSeq_mkDualOfSumBound hbound).symm)⟩

end DualSequence

/-! ### 2. Signed-support functionals, $W(\mathcal{H})$, and norming sets -/

section NormingFamilies

variable {Ω : Type*}

private theorem abs_le_one_of_mem_signedValues {r : ℝ} (hr : r ∈ ({-1, 0, 1} : Set ℝ)) :
    |r| ≤ 1 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hr; rcases hr with rfl | rfl | rfl <;> norm_num

private theorem neg_mem_signedValues {r : ℝ} (hr : r ∈ ({-1, 0, 1} : Set ℝ)) :
    -r ∈ ({-1, 0, 1} : Set ℝ) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hr ⊢
  rcases hr with rfl | rfl | rfl <;> norm_num

private theorem abs_eq_one_of_mem_signedValues_ne_zero {r : ℝ} (hr : r ∈ ({-1, 0, 1} : Set ℝ))
    (hr0 : r ≠ 0) : |r| = 1 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl <;> [norm_num; exact absurd rfl hr0; norm_num]

private theorem sum_abs_le_norm_of_support_mem_cantorClosure {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ]
    {β : Ω → ℝ} (hsupp : Function.support β ∈ cantorClosure ℱ) (hbdd : ∀ k, |β k| ≤ 1)
    (x : CombSpace ℱ) (E : Finset Ω) : ∑ k ∈ E, |β k * x k| ≤ 1 * ‖x‖ := by
  classical
  rw [one_mul]
  obtain ⟨C, hC, hCE⟩ := mem_cantorClosure_iff_finset.mp hsupp E
  let F : Finset Ω := (hℱ.finite hC).toFinset
  have hF_mem : (F : Set Ω) ∈ ℱ := by simpa [F] using hC
  calc ∑ k ∈ E, |β k * x k|
      = ∑ k ∈ E.filter (· ∈ F), |β k * x k| := by
        refine (Finset.sum_filter_of_ne fun k hkE hne ↦ ?_).symm
        by_contra hkF
        have hkC : k ∉ C := fun h ↦ hkF ((hℱ.finite hC).mem_toFinset.mpr h)
        have hk0 : β k = 0 := by_contra fun hβ0 ↦ hkC ((hCE k hkE).mpr hβ0)
        exact hne (by simp [hk0])
    _ ≤ ∑ k ∈ E.filter (· ∈ F), |x k| := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hbdd k)
    _ ≤ ∑ k ∈ F, |x k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ (Finset.mem_filter.mp hk).2)
          fun _ _ _ ↦ abs_nonneg _
    _ ≤ ‖x‖ := CombSpace.sum_abs_le_norm ℱ x hF_mem

/-- Functional in $B(X_{\mathcal{F}}^*)$ associated to a bounded sequence $\beta : \Omega \to
\mathbb{R}$ (`|\beta(k)| \le 1`) with $\mathrm{supp}(\beta) \in \overline{\mathcal{F}}$. -/
def dualOfBoundedSupport (ℱ : Set (Set Ω)) [IsFHC ℱ] (β : Ω → ℝ)
    (hsupp : Function.support β ∈ cantorClosure ℱ) (hbdd : ∀ k, |β k| ≤ 1) :
    StrongDual ℝ (CombSpace ℱ) :=
  mkDualOfSumBound ℱ β 1 (sum_abs_le_norm_of_support_mem_cantorClosure hsupp hbdd)

@[simp]
theorem dualToSeq_dualOfBoundedSupport (ℱ : Set (Set Ω)) [IsFHC ℱ] (β : Ω → ℝ)
    (hsupp : Function.support β ∈ cantorClosure ℱ) (hbdd : ∀ k, |β k| ≤ 1) :
    dualToSeq ℱ (dualOfBoundedSupport ℱ β hsupp hbdd) = β :=
  dualToSeq_mkDualOfSumBound _

/-- Unconditional pairing series for `dualOfBoundedSupport`. -/
theorem hasSum_dualOfBoundedSupport (ℱ : Set (Set Ω)) [IsFHC ℱ] (β : Ω → ℝ)
    (hsupp : Function.support β ∈ cantorClosure ℱ) (hbdd : ∀ k, |β k| ≤ 1) (x : CombSpace ℱ) :
    HasSum (fun k ↦ β k * x k) (dualOfBoundedSupport ℱ β hsupp hbdd x) :=
  hasSum_mkDualOfSumBound _ x

/-- Operator-norm bound $\|g\| \le 1$ for `dualOfBoundedSupport`. -/
theorem norm_dualOfBoundedSupport_le_one (ℱ : Set (Set Ω)) [IsFHC ℱ] (β : Ω → ℝ)
    (hsupp : Function.support β ∈ cantorClosure ℱ) (hbdd : ∀ k, |β k| ≤ 1) :
    ‖dualOfBoundedSupport ℱ β hsupp hbdd‖ ≤ 1 :=
  norm_mkDualOfSumBound_le zero_le_one _

/-- Membership of `dualOfBoundedSupport` in the closed dual unit ball $B(X_{\mathcal{F}}^*)$. -/
theorem dualOfBoundedSupport_mem_closedBall (ℱ : Set (Set Ω)) [IsFHC ℱ] (β : Ω → ℝ)
    (hsupp : Function.support β ∈ cantorClosure ℱ) (hbdd : ∀ k, |β k| ≤ 1) :
    dualOfBoundedSupport ℱ β hsupp hbdd ∈ Metric.closedBall (0 : StrongDual ℝ (CombSpace ℱ)) 1 :=
  mem_closedBall_zero_iff.mpr (norm_dualOfBoundedSupport_le_one ℱ β hsupp hbdd)

/-- Unique realization in $B(X_{\mathcal{F}}^*)$ of any sequence $\beta \in [-1, 1]^\Omega$ with
$\mathrm{supp}(\beta) \in \overline{\mathcal{F}}$. -/
theorem existsUnique_mem_closedBall_dualToSeq_eq (ℱ : Set (Set Ω)) [IsFHC ℱ] (β : Ω → ℝ)
    (hsupp : Function.support β ∈ cantorClosure ℱ) (hbdd : ∀ k, |β k| ≤ 1) :
    ∃! g : StrongDual ℝ (CombSpace ℱ),
      g ∈ Metric.closedBall 0 1 ∧ dualToSeq ℱ g = β :=
  ⟨dualOfBoundedSupport ℱ β hsupp hbdd,
    ⟨dualOfBoundedSupport_mem_closedBall ℱ β hsupp hbdd,
      dualToSeq_dualOfBoundedSupport ℱ β hsupp hbdd⟩,
    fun _ hg ↦ dualToSeq_injective ℱ
      (hg.2.trans (dualToSeq_dualOfBoundedSupport ℱ β hsupp hbdd).symm)⟩

/-- Signed-indicator functional in $B(X_{\mathcal{F}}^*)$ determined by a sequence
$\sigma \in \{-1, 0, 1\}^\Omega$ with $\mathrm{supp}(\sigma) \in \overline{\mathcal{F}}$. -/
def signedFunc (ℱ : Set (Set Ω)) [IsFHC ℱ] (σ : Ω → ℝ)
    (hσ : ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) (hsupp : Function.support σ ∈ cantorClosure ℱ) :
    StrongDual ℝ (CombSpace ℱ) :=
  dualOfBoundedSupport ℱ σ hsupp fun k ↦ abs_le_one_of_mem_signedValues (hσ k)

@[simp]
theorem dualToSeq_signedFunc (ℱ : Set (Set Ω)) [IsFHC ℱ] (σ : Ω → ℝ)
    (hσ : ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) (hsupp : Function.support σ ∈ cantorClosure ℱ) :
    dualToSeq ℱ (signedFunc ℱ σ hσ hsupp) = σ :=
  dualToSeq_dualOfBoundedSupport ℱ σ hsupp _

/-- Agreement of `signedFunc` with `dualOfBoundedSupport` for any proof of $|\sigma(k)| \le 1$. -/
theorem signedFunc_eq_dualOfBoundedSupport (ℱ : Set (Set Ω)) [IsFHC ℱ] (σ : Ω → ℝ)
    (hσ : ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) (hsupp : Function.support σ ∈ cantorClosure ℱ)
    (hbdd : ∀ k, |σ k| ≤ 1) :
    signedFunc ℱ σ hσ hsupp = dualOfBoundedSupport ℱ σ hsupp hbdd :=
  dualToSeq_injective ℱ ((dualToSeq_signedFunc ℱ σ hσ hsupp).trans
    (dualToSeq_dualOfBoundedSupport ℱ σ hsupp hbdd).symm)

/-- Operator-norm bound $\|\sigma\| \le 1$ for `signedFunc`. -/
theorem norm_signedFunc_le_one (ℱ : Set (Set Ω)) [IsFHC ℱ] (σ : Ω → ℝ)
    (hσ : ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) (hsupp : Function.support σ ∈ cantorClosure ℱ) :
    ‖signedFunc ℱ σ hσ hsupp‖ ≤ 1 :=
  norm_dualOfBoundedSupport_le_one ℱ σ hsupp _

/-- The family $W(\mathcal{H}) = \{f \in X_{\mathcal{F}}^* :
(f(e_k))_{k \in \Omega} \in \{-1, 0, 1\}^\Omega,\; \mathrm{supp}(f) \in \mathcal{H}\}$ of
signed-support functionals with supports in $\mathcal{H} \subseteq \mathcal{P}(\Omega)$. -/
def WSet (ℱ : Set (Set Ω)) [IsFHC ℱ] (ℋ : Set (Set Ω)) : Set (StrongDual ℝ (CombSpace ℱ)) :=
  {f | (∀ k, dualToSeq ℱ f k ∈ ({-1, 0, 1} : Set ℝ)) ∧ Function.support (dualToSeq ℱ f) ∈ ℋ}

theorem WSet_def (ℱ : Set (Set Ω)) [IsFHC ℱ] (ℋ : Set (Set Ω)) :
    WSet ℱ ℋ =
      {f | (∀ k, dualToSeq ℱ f k ∈ ({-1, 0, 1} : Set ℝ)) ∧
        Function.support (dualToSeq ℱ f) ∈ ℋ} := by
  rfl

@[simp, grind =]
theorem mem_WSet_iff {ℱ : Set (Set Ω)} [IsFHC ℱ] {ℋ : Set (Set Ω)}
    {f : StrongDual ℝ (CombSpace ℱ)} :
    f ∈ WSet ℱ ℋ ↔
      (∀ k, dualToSeq ℱ f k ∈ ({-1, 0, 1} : Set ℝ)) ∧
        Function.support (dualToSeq ℱ f) ∈ ℋ := by
  rfl

/-- Monotonicity of $W(\mathcal{H})$ in the support family $\mathcal{H}$. -/
theorem WSet_mono {ℱ : Set (Set Ω)} [IsFHC ℱ] {ℋ₁ ℋ₂ : Set (Set Ω)} (h : ℋ₁ ⊆ ℋ₂) :
    WSet ℱ ℋ₁ ⊆ WSet ℱ ℋ₂ :=
  fun _ hf ↦ ⟨hf.1, h hf.2⟩

/-- Membership of `signedFunc` in $W(\mathcal{H})$ whenever $\mathrm{supp}(\sigma) \in
\mathcal{H}$. -/
theorem signedFunc_mem_WSet {ℱ : Set (Set Ω)} [IsFHC ℱ] {σ : Ω → ℝ}
    (hσ : ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) (hsupp : Function.support σ ∈ cantorClosure ℱ)
    {ℋ : Set (Set Ω)} (hℋ : Function.support σ ∈ ℋ) :
    signedFunc ℱ σ hσ hsupp ∈ WSet ℱ ℋ := by
  rw [mem_WSet_iff, dualToSeq_signedFunc]
  exact ⟨hσ, hℋ⟩

/-- Closure of $W(\mathcal{H})$ under negation. -/
theorem neg_mem_WSet {ℱ : Set (Set Ω)} [IsFHC ℱ] {ℋ : Set (Set Ω)}
    {f : StrongDual ℝ (CombSpace ℱ)} (hf : f ∈ WSet ℱ ℋ) : -f ∈ WSet ℱ ℋ := by
  rw [mem_WSet_iff, dualToSeq_neg]
  exact ⟨fun k ↦ neg_mem_signedValues (hf.1 k), by simpa [Function.support_neg] using hf.2⟩

/-- Symmetry $-W(\mathcal{H}) = W(\mathcal{H})$ of the signed-support set. -/
@[simp]
theorem neg_WSet (ℱ : Set (Set Ω)) [IsFHC ℱ] (ℋ : Set (Set Ω)) :
    -WSet ℱ ℋ = WSet ℱ ℋ := by
  ext f
  exact ⟨fun hf ↦ by simpa using neg_mem_WSet (Set.mem_neg.mp hf),
    fun hf ↦ Set.mem_neg.mpr (neg_mem_WSet hf)⟩

/-- Whenever $\mathcal{H} \subseteq \overline{\mathcal{F}}$, $W(\mathcal{H})$ is contained in the
closed unit ball $B(X_{\mathcal{F}}^*)$. -/
theorem WSet_subset_closedBall {ℱ : Set (Set Ω)} [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℋ : ℋ ⊆ cantorClosure ℱ) :
    WSet ℱ ℋ ⊆ Metric.closedBall (0 : StrongDual ℝ (CombSpace ℱ)) 1 := by
  intro f hf
  have heq : f = signedFunc ℱ (dualToSeq ℱ f) hf.1 (hℋ hf.2) :=
    dualToSeq_injective ℱ (dualToSeq_signedFunc ℱ _ hf.1 (hℋ hf.2)).symm
  rw [heq, mem_closedBall_zero_iff]
  exact norm_signedFunc_le_one ℱ _ hf.1 (hℋ hf.2)

private theorem abs_eval_le_norm_of_mem_WSet {ℱ : Set (Set Ω)} [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℋ : ℋ ⊆ cantorClosure ℱ) {f : StrongDual ℝ (CombSpace ℱ)} (hf : f ∈ WSet ℱ ℋ)
    (x : CombSpace ℱ) : |f x| ≤ ‖x‖ := by
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp (WSet_subset_closedBall hℋ hf)
  have hfx : |f x| ≤ ‖f‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using f.le_opNorm x
  exact hfx.trans (mul_le_of_le_one_left (norm_nonneg x) hf1)

private theorem bddAbove_abs_eval_WSet {ℱ : Set (Set Ω)} [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℋ : ℋ ⊆ cantorClosure ℱ) (x : CombSpace ℱ) :
    BddAbove ((fun f : StrongDual ℝ (CombSpace ℱ) ↦ |f x|) '' WSet ℱ ℋ) :=
  ⟨‖x‖, by rintro _ ⟨f, hf, rfl⟩; exact abs_eval_le_norm_of_mem_WSet hℋ hf x⟩

private theorem WSet_nonempty_of_nonempty {ℱ : Set (Set Ω)} [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℋ : ℋ ⊆ cantorClosure ℱ) (hne : ℋ.Nonempty) : (WSet ℱ ℋ).Nonempty := by
  obtain ⟨M, hM⟩ := hne
  let σ₀ : Ω → ℝ := M.indicator 1
  have hσ : ∀ k, σ₀ k ∈ ({-1, 0, 1} : Set ℝ) := fun k ↦ by
    by_cases hk : k ∈ M <;> simp [σ₀, hk]
  have hsupp : Function.support σ₀ = M := by
    ext k; by_cases hk : k ∈ M <;> simp [σ₀, hk]
  exact ⟨signedFunc ℱ σ₀ hσ (hsupp ▸ hℋ hM),
    signedFunc_mem_WSet hσ (hsupp ▸ hℋ hM) (hsupp ▸ hM)⟩

/-- Every functional in $W(\overline{\mathcal{F}})$ with nonempty support has dual norm $1$. -/
theorem norm_eq_one_of_mem_WSet {ℱ : Set (Set Ω)} [IsFHC ℱ] {f : StrongDual ℝ (CombSpace ℱ)}
    (hf : f ∈ WSet ℱ (cantorClosure ℱ)) (hne : Function.support (dualToSeq ℱ f) ≠ ∅) :
    ‖f‖ = 1 := by
  refine le_antisymm (mem_closedBall_zero_iff.mp (WSet_subset_closedBall Subset.rfl hf)) ?_
  obtain ⟨k, hk⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact abs_eq_one_of_mem_signedValues_ne_zero (hf.1 k) hk ▸ abs_dualToSeq_le_norm ℱ f k

private theorem exists_mem_chain_agree_finset {c : Set (Set Ω)} (hc : IsChain (· ⊆ ·) c)
    (hcne : c.Nonempty) (J : Finset Ω) (hJ : (J : Set Ω) ⊆ ⋃₀ c) :
    ∃ B ∈ c, (J : Set Ω) ⊆ B := by
  classical
  induction J using Finset.induction_on with
  | empty => obtain ⟨B, hB⟩ := hcne; exact ⟨B, hB, by simp⟩
  | insert a t hat ih =>
    obtain ⟨B₁, hB₁, haB₁⟩ := mem_sUnion.mp (hJ (Finset.mem_insert_self a t))
    obtain ⟨B₂, hB₂, htB₂⟩ :=
      ih (Subset.trans (fun _ hx ↦ Finset.mem_insert_of_mem hx) hJ)
    rcases hc.total hB₁ hB₂ with h₁₂ | h₂₁
    · exact ⟨B₂, hB₂, fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ h₁₂ haB₁) (htB₂ ·)⟩
    · exact ⟨B₁, hB₁, fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ haB₁) (fun h ↦ h₂₁ (htB₂ h))⟩

/-- Every element of $\overline{\mathcal{C}}$ is contained in a $\subseteq$-maximal element of
$\overline{\mathcal{C}}$. -/
theorem exists_subset_maxSubsets_cantorClosure {𝒞 : Set (Set Ω)} {A : Set Ω}
    (hA : A ∈ cantorClosure 𝒞) :
    ∃ M ∈ maxSubsets (cantorClosure 𝒞), A ⊆ M := by
  classical
  let S : Set (Set Ω) := {B ∈ cantorClosure 𝒞 | A ⊆ B}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ B ∈ c, B ⊆ ub := by
    intro c hcS hc hcne
    refine ⟨⋃₀ c, ⟨mem_cantorClosure_iff_finset.mpr fun I ↦ ?_, ?_⟩,
      fun B hB ↦ subset_sUnion_of_mem hB⟩
    · obtain ⟨B, hBc, hJB⟩ := exists_mem_chain_agree_finset hc hcne
        (I.filter (· ∈ ⋃₀ c)) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      obtain ⟨C, hC, hCB⟩ := mem_cantorClosure_iff_finset.mp (hcS hBc).1 I
      exact ⟨C, hC, fun k hkI ↦ (hCB k hkI).trans ⟨fun hkB ↦ subset_sUnion_of_mem hBc hkB,
        fun hkU ↦ hJB (Finset.mem_filter.mpr ⟨hkI, hkU⟩)⟩⟩
    · obtain ⟨B₀, hB₀⟩ := hcne
      exact (hcS hB₀).2.trans (subset_sUnion_of_mem hB₀)
  obtain ⟨M, hAM, hMmax⟩ := zorn_subset_nonempty S hchain A ⟨hA, Subset.rfl⟩
  exact ⟨M, mem_maxSubsets_iff.mpr ⟨hMmax.prop.1,
    fun B hB hMB ↦ Subset.antisymm (hMmax.le_of_ge ⟨hB, hAM.trans hMB⟩ hMB) hMB⟩, hAM⟩

/-- When $\mathcal{C}$ covers $\Omega$, the maximal elements $\max(\overline{\mathcal{C}})$ also
cover $\Omega$. -/
instance instIsCoverMaxSubsetsCantorClosure (𝒞 : Set (Set Ω)) [h𝒞 : IsCover 𝒞] :
    IsCover (maxSubsets (cantorClosure 𝒞)) where
  covers k := by
    obtain ⟨C, hC, hkC⟩ := h𝒞.covers k
    obtain ⟨M, hM, hCM⟩ := exists_subset_maxSubsets_cantorClosure (subset_cantorClosure 𝒞 hC)
    exact ⟨M, hM, hCM hkC⟩

private theorem norm_eq_sSup_WSet_of_forall_mem_exists_subset {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ]
    {ℋ : Set (Set Ω)} (hℋ_sub : ℋ ⊆ cantorClosure ℱ)
    (hℱ_cov : ∀ F ∈ ℱ, ∃ M ∈ ℋ, F ⊆ M) (x : CombSpace ℱ) :
    ‖x‖ = sSup ((fun f : StrongDual ℝ (CombSpace ℱ) ↦ |f x|) '' WSet ℱ ℋ) := by
  classical
  obtain ⟨M₀, hM₀, -⟩ := hℱ_cov ∅ hℱ.empty_mem
  have hW_ne := WSet_nonempty_of_nonempty hℋ_sub ⟨M₀, hM₀⟩
  have hbdd := bddAbove_abs_eval_WSet hℋ_sub x
  refine le_antisymm ?_ (csSup_le (hW_ne.image _) <| by
    rintro _ ⟨f, hf, rfl⟩; exact abs_eval_le_norm_of_mem_WSet hℋ_sub hf x)
  have hsup_nn : 0 ≤ sSup ((fun f : StrongDual ℝ (CombSpace ℱ) ↦ |f x|) '' WSet ℱ ℋ) := by
    obtain ⟨f₀, hf₀⟩ := hW_ne
    exact (abs_nonneg (f₀ x)).trans (le_csSup hbdd (mem_image_of_mem _ hf₀))
  rw [CombSpace.norm_le_iff hsup_nn,
    combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ hℱ.finite hG)]
  refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
  obtain ⟨M, hM, hFM⟩ := hℱ_cov (F : Set Ω) hF
  let sgn : Ω → ℝ := fun k ↦ if 0 ≤ x k then 1 else -1
  let σ : ℝ → Ω → ℝ := fun c k ↦ if k ∈ F then sgn k else if k ∈ M then c else 0
  have hσ_val : ∀ c ∈ ({-1, 1} : Set ℝ), ∀ k, σ c k ∈ ({-1, 0, 1} : Set ℝ) := by
    rintro c (rfl | rfl) k <;> { simp only [σ, sgn]; split_ifs <;> simp }
  have hσ_supp : ∀ c : ℝ, c ≠ 0 → Function.support (σ c) = M := fun c hc ↦ by
    ext k
    by_cases hkF : k ∈ F
    · simp only [Function.mem_support, σ, hkF, ↓reduceIte, sgn, hFM hkF, iff_true]
      split_ifs <;> norm_num
    · by_cases hkM : k ∈ M <;> simp [σ, hkF, hkM, hc]
  have hsupp₁ := hσ_supp 1 one_ne_zero
  have hsupp₂ := hσ_supp (-1) (by norm_num)
  let f₁ := signedFunc ℱ (σ 1) (hσ_val 1 (by simp)) (hsupp₁ ▸ hℋ_sub hM)
  let f₂ := signedFunc ℱ (σ (-1)) (hσ_val (-1) (by simp)) (hsupp₂ ▸ hℋ_sub hM)
  have hf₁ : f₁ ∈ WSet ℱ ℋ := signedFunc_mem_WSet _ _ (hsupp₁ ▸ hM)
  have hf₂ : f₂ ∈ WSet ℱ ℋ := signedFunc_mem_WSet _ _ (hsupp₂ ▸ hM)
  have hsum_pair : f₁ x + f₂ x = 2 * ∑ k ∈ F, |x k| := by
    have hadd := (hasSum_dual_pairing ℱ f₁ x).add (hasSum_dual_pairing ℱ f₂ x)
    simp only [f₁, f₂, dualToSeq_signedFunc] at hadd
    have hfin : HasSum (fun k ↦ σ 1 k * x k + σ (-1) k * x k)
        (∑ k ∈ F, (σ 1 k * x k + σ (-1) k * x k)) :=
      hasSum_sum_of_ne_finset_zero fun k hkF ↦ by
        by_cases hkM : k ∈ M <;> simp [σ, hkF, hkM]
    rw [hadd.unique hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hkF ↦ ?_
    simp only [σ, hkF, ↓reduceIte, sgn]
    split_ifs with hxk <;> [rw [abs_of_nonneg hxk]; rw [abs_of_neg (not_le.mp hxk)]] <;> ring
  have hmax : ∑ k ∈ F, |x k| ≤ |f₁ x| ∨ ∑ k ∈ F, |x k| ≤ |f₂ x| := by
    by_contra! hlt
    have hle_abs := add_le_add (le_abs_self (f₁ x)) (le_abs_self (f₂ x))
    linarith
  exact hmax.elim (fun h ↦ h.trans (le_csSup hbdd (mem_image_of_mem _ hf₁)))
    (fun h ↦ h.trans (le_csSup hbdd (mem_image_of_mem _ hf₂)))

private theorem toWeakDual_image_eq_preimage {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (s : Set (StrongDual ℝ X)) :
    StrongDual.toWeakDual '' s = WeakDual.toStrongDual ⁻¹' s := by
  ext φ
  exact ⟨fun ⟨f, hf, hφ⟩ ↦ hφ ▸ hf, fun hφ ↦ ⟨WeakDual.toStrongDual φ, hφ, rfl⟩⟩

private theorem WSet_norming_of_forall_mem_exists_subset {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ]
    {ℋ : Set (Set Ω)} (hℋ : ℋ ⊆ cantorClosure ℱ) (hcov : ∀ F ∈ ℱ, ∃ M ∈ ℋ, F ⊆ M) :
    -WSet ℱ ℋ = WSet ℱ ℋ ∧
      WSet ℱ ℋ ⊆ Metric.closedBall 0 1 ∧
      (∀ x : CombSpace ℱ,
        ‖x‖ = sSup ((fun f : StrongDual ℝ (CombSpace ℱ) ↦ |f x|) '' WSet ℱ ℋ)) ∧
      closure (convexHull ℝ (StrongDual.toWeakDual '' WSet ℱ ℋ)) =
        StrongDual.toWeakDual '' Metric.closedBall 0 1 := by
  have hnorm := norm_eq_sSup_WSet_of_forall_mem_exists_subset hℋ hcov
  obtain ⟨M₀, hM₀, -⟩ := hcov ∅ hℱ.empty_mem
  have hne := WSet_nonempty_of_nonempty hℋ ⟨M₀, hM₀⟩
  refine ⟨neg_WSet ℱ ℋ, WSet_subset_closedBall hℋ, hnorm, ?_⟩
  rw [toWeakDual_image_eq_preimage (Metric.closedBall 0 1)]
  exact StrongDual.closure_convexHull_toWeakDual_eq_closedBall_of_sSup hne
    (fun _ hf ↦ neg_mem_WSet hf)
    (fun _ hf ↦ mem_closedBall_zero_iff.mp (WSet_subset_closedBall hℋ hf))
    (fun x ↦ (hnorm x).le)

/-- Norming and bipolar properties of $W(\mathcal{H})$ for $\mathcal{F} \subseteq \mathcal{H}
\subseteq \overline{\mathcal{F}}$: $W(\mathcal{H})$ is symmetric, contained in
$B(X_{\mathcal{F}}^*)$, norms $X_{\mathcal{F}}$, and its weak$^*$-closed convex hull equals
$B(X_{\mathcal{F}}^*)$. -/
theorem WSet_norming (ℱ : Set (Set Ω)) [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℱℋ : ℱ ⊆ ℋ) (hℋ : ℋ ⊆ cantorClosure ℱ) :
    -WSet ℱ ℋ = WSet ℱ ℋ ∧
      WSet ℱ ℋ ⊆ Metric.closedBall 0 1 ∧
      (∀ x : CombSpace ℱ,
        ‖x‖ = sSup ((fun f : StrongDual ℝ (CombSpace ℱ) ↦ |f x|) '' WSet ℱ ℋ)) ∧
      closure (convexHull ℝ (StrongDual.toWeakDual '' WSet ℱ ℋ)) =
        StrongDual.toWeakDual '' Metric.closedBall 0 1 :=
  WSet_norming_of_forall_mem_exists_subset hℋ fun F hF ↦ ⟨F, hℱℋ hF, Subset.rfl⟩

/-- The maximal-support family $W(\max(\overline{\mathcal{F}}))$ also norms $X_{\mathcal{F}}$ and
has weak$^*$-closed convex hull equal to $B(X_{\mathcal{F}}^*)$. -/
theorem WSet_maxSubsets_norming (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    -WSet ℱ (maxSubsets (cantorClosure ℱ)) = WSet ℱ (maxSubsets (cantorClosure ℱ)) ∧
      WSet ℱ (maxSubsets (cantorClosure ℱ)) ⊆ Metric.closedBall 0 1 ∧
      (∀ x : CombSpace ℱ,
        ‖x‖ = sSup ((fun f : StrongDual ℝ (CombSpace ℱ) ↦ |f x|) ''
          WSet ℱ (maxSubsets (cantorClosure ℱ)))) ∧
      closure (convexHull ℝ (StrongDual.toWeakDual '' WSet ℱ (maxSubsets (cantorClosure ℱ)))) =
        StrongDual.toWeakDual '' Metric.closedBall 0 1 :=
  WSet_norming_of_forall_mem_exists_subset (maxSubsets_subset _) fun _ hF ↦
    exists_subset_maxSubsets_cantorClosure (subset_cantorClosure ℱ hF)

end NormingFamilies

/-! ### 3. Weak$^*$--product homeomorphism, compactness, and $C(W(\overline{\mathcal{F}}))$ -/

section TopologyAndContinuousMap

variable {Ω : Type*}

/-- Coordinatewise sequence space $\{\sigma \in \{-1, 0, 1\}^\Omega : \mathrm{supp}(\sigma) \in
\mathcal{H}\} \subseteq \mathbb{R}^\Omega$ equipped with the subspace product topology. -/
def signedSeqSet (ℋ : Set (Set Ω)) : Set (Ω → ℝ) :=
  {σ : Ω → ℝ | (∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) ∧ Function.support σ ∈ ℋ}

theorem signedSeqSet_def (ℋ : Set (Set Ω)) :
    signedSeqSet ℋ =
      {σ : Ω → ℝ | (∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) ∧ Function.support σ ∈ ℋ} := by
  rfl

@[simp, grind =]
theorem mem_signedSeqSet_iff {ℋ : Set (Set Ω)} {σ : Ω → ℝ} :
    σ ∈ signedSeqSet ℋ ↔
      (∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) ∧ Function.support σ ∈ ℋ := by
  rfl

private def wSetToSignedSeq (ℱ : Set (Set Ω)) [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (φ : StrongDual.toWeakDual '' WSet ℱ ℋ) : signedSeqSet ℋ :=
  ⟨dualToSeq ℱ (WeakDual.toStrongDual φ.1), by
    rcases φ.2 with ⟨f, hf, hφ⟩
    have heq : WeakDual.toStrongDual φ.1 = f := by rw [← hφ]; rfl
    rwa [mem_signedSeqSet_iff, heq]⟩

private def signedSeqToWSet (ℱ : Set (Set Ω)) [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℋ : ℋ ⊆ cantorClosure ℱ) (σ : signedSeqSet ℋ) :
    StrongDual.toWeakDual '' WSet ℱ ℋ :=
  ⟨StrongDual.toWeakDual (signedFunc ℱ σ.1 σ.2.1 (hℋ σ.2.2)),
    mem_image_of_mem _ (signedFunc_mem_WSet σ.2.1 (hℋ σ.2.2) σ.2.2)⟩

/-- Homeomorphism between $(W(\mathcal{H}), w^*)$ and the subspace `signedSeqSet ℋ` of the
product space $\mathbb{R}^\Omega$ for any $\mathcal{H} \subseteq \overline{\mathcal{F}}$. -/
def wSetHomeomorphSignedSeqSet (ℱ : Set (Set Ω)) [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℋ : ℋ ⊆ cantorClosure ℱ) :
    (StrongDual.toWeakDual '' WSet ℱ ℋ) ≃ₜ signedSeqSet ℋ where
  toFun := wSetToSignedSeq ℱ
  invFun := signedSeqToWSet ℱ hℋ
  left_inv φ := by
    apply Subtype.ext
    rcases φ.2 with ⟨f, _, hφ⟩
    have heq : WeakDual.toStrongDual φ.1 = f := by rw [← hφ]; rfl
    let τ := wSetToSignedSeq ℱ φ
    have hfun : signedFunc ℱ τ.1 τ.2.1 (hℋ τ.2.2) = f :=
      dualToSeq_injective ℱ ((dualToSeq_signedFunc ℱ τ.1 τ.2.1 (hℋ τ.2.2)).trans
        (congrArg (dualToSeq ℱ) heq))
    exact (congrArg StrongDual.toWeakDual hfun).trans hφ
  right_inv σ := Subtype.ext (dualToSeq_signedFunc ℱ σ.1 σ.2.1 (hℋ σ.2.2))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    simp only [dualToSeq_apply, WeakDual.toStrongDual_apply]
    exact Continuous.comp (WeakDual.eval_continuous (CombSpace.basisVec ℱ k)) continuous_subtype_val
  continuous_invFun := by
    classical
    apply Continuous.subtype_mk
    apply WeakDual.continuous_of_continuous_eval
    intro x
    simp only [StrongDual.toWeakDual_apply]
    let F_approx : Finset Ω → signedSeqSet ℋ → ℝ := fun E σ ↦ ∑ k ∈ E, σ.1 k * x k
    refine TendstoUniformly.continuous (F := F_approx) (p := atTop) ?_ ?_
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨E₀, hE₀⟩ :=
        Metric.tendsto_atTop.mp (CombSpace.tendsto_projCLM_finset ℱ x) (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨E₀, fun E hE σ ↦ ?_⟩
      let f := signedFunc ℱ σ.1 σ.2.1 (hℋ σ.2.2)
      have hFE : F_approx E σ = f (CombSpace.projCLM ℱ (E : Set Ω) x) := by
        simp only [F_approx, CombSpace.projCLM_finset_eq_sum, map_sum, map_smul, smul_eq_mul,
          ← dualToSeq_apply, f, dualToSeq_signedFunc]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm (σ.1 k) (x k)
      change dist (f x) (F_approx E σ) < ε
      rw [hFE, Real.dist_eq, ← map_sub]
      have hle1 : |f (x - CombSpace.projCLM ℱ (E : Set Ω) x)| ≤
          ‖f‖ * ‖x - CombSpace.projCLM ℱ (E : Set Ω) x‖ := by
        simpa [Real.norm_eq_abs] using f.le_opNorm (x - CombSpace.projCLM ℱ (E : Set Ω) x)
      have hle2 : ‖f‖ * ‖x - CombSpace.projCLM ℱ (E : Set Ω) x‖ ≤
          ‖CombSpace.projCLM ℱ (E : Set Ω) x - x‖ := by
        rw [norm_sub_rev x]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_signedFunc_le_one ℱ _ _ _)
      have hlt : ‖CombSpace.projCLM ℱ (E : Set Ω) x - x‖ < ε / 2 := by
        simpa [dist_eq_norm] using hE₀ E hE
      linarith
    · refine Filter.Eventually.frequently <| Filter.Eventually.of_forall fun E ↦ ?_
      dsimp only [F_approx]
      induction E using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t hat ih =>
        simp only [Finset.sum_insert hat]
        exact Continuous.add
          (Continuous.mul (Continuous.comp (continuous_apply a) continuous_subtype_val)
            continuous_const)
          ih

@[simp]
theorem wSetHomeomorphSignedSeqSet_apply_coe (ℱ : Set (Set Ω)) [IsFHC ℱ] {ℋ : Set (Set Ω)}
    (hℋ : ℋ ⊆ cantorClosure ℱ) (φ : StrongDual.toWeakDual '' WSet ℱ ℋ) :
    (wSetHomeomorphSignedSeqSet ℱ hℋ φ : Ω → ℝ) = dualToSeq ℱ (WeakDual.toStrongDual φ.1) := by
  rfl

private def signedCube (Ω : Type*) : Set (Ω → ℝ) :=
  Set.pi Set.univ fun _ : Ω ↦ ({-1, 0, 1} : Set ℝ)

private theorem isCompact_signedCube (Ω : Type*) : IsCompact (signedCube Ω) := by
  have hfin : (({-1, 0, 1} : Set ℝ)).Finite :=
    ((Set.finite_singleton (1 : ℝ)).insert 0).insert (-1)
  exact isCompact_univ_pi fun _ ↦ hfin.isCompact

private theorem continuous_supportCantor_on_subset {S : Set (Ω → ℝ)}
    (hS : ∀ σ ∈ S, ∀ k, σ k ∈ ({-1, 0, 1} : Set ℝ)) :
    Continuous (fun σ : S ↦ setToCantor (Function.support σ.1)) := by
  refine continuous_pi fun k ↦ continuous_def.mpr fun U _ ↦ ?_
  let g : S → Bool := fun σ ↦ setToCantor (Function.support σ.1) k
  have htrue : IsOpen (g ⁻¹' {true}) := by
    have heq : g ⁻¹' {true} = {σ : S | (1 / 2 : ℝ) < |σ.1 k|} := by
      ext σ
      simp only [mem_preimage, mem_singleton_iff, g, setToCantor_apply_eq_true_iff,
        Function.mem_support, Set.mem_ofPred_eq]
      have hk := hS σ.1 σ.2 k
      simp only [mem_insert_iff, mem_singleton_iff] at hk
      rcases hk with h | h | h <;> simp [h] <;> norm_num
    rw [heq]
    exact isOpen_lt continuous_const (((continuous_apply k).comp continuous_subtype_val).abs)
  have hfalse : IsOpen (g ⁻¹' {false}) := by
    have heq : g ⁻¹' {false} = {σ : S | |σ.1 k| < (1 / 2 : ℝ)} := by
      ext σ
      simp only [mem_preimage, mem_singleton_iff, g, setToCantor_apply_eq_false_iff,
        Function.mem_support, not_not, Set.mem_ofPred_eq]
      have hk := hS σ.1 σ.2 k
      simp only [mem_insert_iff, mem_singleton_iff] at hk
      rcases hk with h | h | h <;> simp [h] <;> norm_num
    rw [heq]
    exact isOpen_lt (((continuous_apply k).comp continuous_subtype_val).abs) continuous_const
  by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
  · have heq : g ⁻¹' U = Set.univ := by
      ext σ; simp only [mem_preimage, mem_univ, iff_true]; cases h : g σ <;> [exact hf; exact ht]
    exact heq ▸ isOpen_univ
  · have heq : g ⁻¹' U = g ⁻¹' {true} := by
      ext σ; simp only [mem_preimage, mem_singleton_iff]; cases h : g σ <;> simp [ht, hf]
    exact heq ▸ htrue
  · have heq : g ⁻¹' U = g ⁻¹' {false} := by
      ext σ; simp only [mem_preimage, mem_singleton_iff]; cases h : g σ <;> simp [ht, hf]
    exact heq ▸ hfalse
  · have heq : g ⁻¹' U = ∅ := by
      ext σ; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      cases h : g σ <;> [exact hf; exact ht]
    exact heq ▸ isOpen_empty

/-- Compactness of `signedSeqSet ℋ` in $\mathbb{R}^\Omega$ is equivalent to compactness of
$\mathcal{H}$ in $\mathcal{P}(\Omega) \simeq 2^\Omega$. -/
theorem isCompact_signedSeqSet_iff_isCantorCompact (ℋ : Set (Set Ω)) :
    IsCompact (signedSeqSet ℋ) ↔ IsCantorCompact ℋ := by
  refine ⟨fun hcomp ↦ ?_, fun hH ↦ ?_⟩
  · have _ : CompactSpace (signedSeqSet ℋ) := isCompact_iff_compactSpace.mp hcomp
    let Φ : signedSeqSet ℋ → (Ω → Bool) := fun σ ↦ setToCantor (Function.support σ.1)
    have hrange : Set.range Φ = setToCantor '' ℋ := by
      ext x
      refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨Function.support σ.1, σ.2.2, hσ⟩, fun ⟨A, hA, hx⟩ ↦ ?_⟩
      let σA : Ω → ℝ := A.indicator 1
      have hval : ∀ k, σA k ∈ ({-1, 0, 1} : Set ℝ) := fun k ↦ by
        by_cases hk : k ∈ A <;> simp [σA, hk]
      have hsupp : Function.support σA = A := by
        ext k; by_cases hk : k ∈ A <;> simp [σA, hk]
      exact ⟨⟨σA, hval, hsupp ▸ hA⟩, by simp [Φ, hsupp, hx]⟩
    rw [isCantorCompact_iff, ← hrange]
    exact isCompact_range (continuous_supportCantor_on_subset fun _ hσ ↦ hσ.1)
  · have _ : CompactSpace (signedCube Ω) :=
      isCompact_iff_compactSpace.mp (isCompact_signedCube Ω)
    let Ψ : signedCube Ω → (Ω → Bool) := fun σ ↦ setToCantor (Function.support σ.1)
    have hcl : IsClosed (Ψ ⁻¹' (setToCantor '' ℋ)) :=
      (isCantorClosed_iff.mp (isCantorCompact_iff_isCantorClosed.mp hH)).preimage
        (continuous_supportCantor_on_subset (S := signedCube Ω) fun _ hσ k ↦ hσ k (mem_univ k))
    have himg : Subtype.val '' (Ψ ⁻¹' (setToCantor '' ℋ)) = signedSeqSet ℋ := by
      ext σ
      refine ⟨fun ⟨τ, hτ, hστ⟩ ↦ ?_, fun hσ ↦
        ⟨⟨σ, fun k _ ↦ (mem_signedSeqSet_iff.mp hσ).1 k⟩,
          mem_image_of_mem setToCantor (mem_signedSeqSet_iff.mp hσ).2, rfl⟩⟩
      subst hστ
      rcases hτ with ⟨A, hA, hAeq⟩
      exact ⟨fun k ↦ τ.2 k (mem_univ k), setToCantor.injective hAeq ▸ hA⟩
    rw [← himg]
    exact hcl.isCompact.image continuous_subtype_val

/-- For $\mathcal{H} \subseteq \overline{\mathcal{F}}$, $(W(\mathcal{H}), w^*)$ is compact iff
$\mathcal{H} \subseteq \mathcal{P}(\Omega)$ is compact. -/
theorem isCompact_toWeakDual_WSet_iff_isCantorCompact (ℱ : Set (Set Ω)) [IsFHC ℱ]
    {ℋ : Set (Set Ω)} (hℋ : ℋ ⊆ cantorClosure ℱ) :
    IsCompact (StrongDual.toWeakDual '' WSet ℱ ℋ) ↔ IsCantorCompact ℋ := by
  rw [← isCompact_signedSeqSet_iff_isCantorCompact, isCompact_iff_compactSpace,
    isCompact_iff_compactSpace]
  exact ⟨fun _ ↦ (wSetHomeomorphSignedSeqSet ℱ hℋ).compactSpace,
    fun _ ↦ (wSetHomeomorphSignedSeqSet ℱ hℋ).symm.compactSpace⟩

/-- Weak$^*$ compactness of $W(\overline{\mathcal{F}})$. -/
theorem isCompact_toWeakDual_WSet_cantorClosure (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsCompact (StrongDual.toWeakDual '' WSet ℱ (cantorClosure ℱ)) :=
  (isCompact_toWeakDual_WSet_iff_isCantorCompact ℱ Subset.rfl).mpr
    (isCantorCompact_cantorClosure ℱ)

/-- Weak$^*$ closedness of $W(\overline{\mathcal{F}})$. -/
theorem isClosed_toWeakDual_WSet_cantorClosure (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    IsClosed (StrongDual.toWeakDual '' WSet ℱ (cantorClosure ℱ)) :=
  (isCompact_toWeakDual_WSet_cantorClosure ℱ).isClosed

/-- Compact-space instance on $(W(\overline{\mathcal{F}}), w^*)$. -/
instance instCompactSpaceToWeakDualWSetCantorClosure (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    CompactSpace (StrongDual.toWeakDual '' WSet ℱ (cantorClosure ℱ)) :=
  isCompact_iff_compactSpace.mp (isCompact_toWeakDual_WSet_cantorClosure ℱ)

/-- Canonical linear isometric embedding
$X_{\mathcal{F}} \hookrightarrow C(W(\overline{\mathcal{F}}), w^*)$ given by point evaluation
$x \mapsto (\varphi \mapsto \varphi(x))$. -/
def CombSpace.toContinuousMapWSetLI (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    CombSpace ℱ →ₗᵢ[ℝ] C(StrongDual.toWeakDual '' WSet ℱ (cantorClosure ℱ), ℝ) where
  toFun x := ⟨fun φ ↦ φ.1 x, (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
  map_add' x y := by ext φ; exact map_add φ.1 x y
  map_smul' c x := by ext φ; exact map_smul φ.1 c x
  norm_map' x := by
    let F : C(StrongDual.toWeakDual '' WSet ℱ (cantorClosure ℱ), ℝ) :=
      ⟨fun φ ↦ φ.1 x, (WeakDual.eval_continuous x).comp continuous_subtype_val⟩
    change ‖F‖ = ‖x‖
    have hnorm := (WSet_norming ℱ (subset_cantorClosure ℱ) Subset.rfl).2.2.1 x
    have hne := WSet_nonempty_of_nonempty (ℱ := ℱ) Subset.rfl
      ⟨∅, subset_cantorClosure ℱ IsFHC.empty_mem⟩
    refine le_antisymm ((ContinuousMap.norm_le F (norm_nonneg x)).mpr fun φ ↦ ?_) ?_
    · rcases φ.2 with ⟨f, hf, hφ⟩
      have hval : ‖F φ‖ = |f x| := by change |φ.1 x| = |f x|; rw [← hφ]; rfl
      exact hval ▸ abs_eval_le_norm_of_mem_WSet Subset.rfl hf x
    · rw [hnorm]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩
      simpa [F, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm F ⟨StrongDual.toWeakDual f, mem_image_of_mem _ hf⟩

@[simp]
theorem CombSpace.toContinuousMapWSetLI_apply (ℱ : Set (Set Ω)) [IsFHC ℱ] (x : CombSpace ℱ)
    (φ : StrongDual.toWeakDual '' WSet ℱ (cantorClosure ℱ)) :
    CombSpace.toContinuousMapWSetLI ℱ x φ = φ.1 x := by
  rfl

end TopologyAndContinuousMap

/-! ### 4. Combinatorial characterization of $\mathrm{Ext}(B(X_{\mathcal{F}}^*))$ -/

section ExtremePoints

variable {Ω : Type*}

private theorem add_smul_coordCLM_mem_WSet {ℱ : Set (Set Ω)} [IsFHC ℱ]
    {f : StrongDual ℝ (CombSpace ℱ)} (hf : f ∈ WSet ℱ (cantorClosure ℱ)) {k : Ω}
    (hfk0 : dualToSeq ℱ f k = 0)
    (hunion : Function.support (dualToSeq ℱ f) ∪ {k} ∈ cantorClosure ℱ)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    f + c • CombSpace.coordCLM ℱ k ∈ WSet ℱ (cantorClosure ℱ) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hjk : j = k
    · subst hjk; rcases hc with rfl | rfl <;> simp [hfk0]
    · simp [dualToSeq_coordCLM_of_ne ℱ hjk, hf.1 j]
  · have hsupp_eq : Function.support (dualToSeq ℱ (f + c • CombSpace.coordCLM ℱ k)) =
        Function.support (dualToSeq ℱ f) ∪ {k} := by
      ext j
      by_cases hjk : j = k
      · subst hjk; rcases hc with rfl | rfl <;> simp [hfk0]
      · simp [dualToSeq_coordCLM_of_ne ℱ hjk, hjk]
    rwa [hsupp_eq]

private theorem extremePoints_closedBall_dual_subset (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ (CombSpace ℱ)) 1) ⊆
      WSet ℱ (maxSubsets (cantorClosure ℱ)) := by
  have hnorm_W := (WSet_norming ℱ (subset_cantorClosure ℱ) Subset.rfl).2.2.1
  have hne := WSet_nonempty_of_nonempty (ℱ := ℱ) Subset.rfl
    ⟨∅, subset_cantorClosure ℱ IsFHC.empty_mem⟩
  have hsub_W : Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ (CombSpace ℱ)) 1) ⊆
      WSet ℱ (cantorClosure ℱ) := by
    refine StrongDual.extremePoints_closedBall_subset_of_isClosed_toWeakDual
      (fun _ hf ↦ neg_mem_WSet hf)
      (fun _ hf ↦ mem_closedBall_zero_iff.mp (WSet_subset_closedBall Subset.rfl hf))
      (fun x r hr ↦ ?_) (isClosed_toWeakDual_WSet_cantorClosure ℱ)
    rcases lt_or_ge r 0 with hr0 | hr0
    · obtain ⟨f₀, hf₀⟩ := hne
      exact ⟨f₀, hf₀, hr0.trans_le (abs_nonneg _)⟩
    · obtain ⟨_, ⟨f, hf, rfl⟩, hrf⟩ :=
        (lt_csSup_iff (bddAbove_abs_eval_WSet Subset.rfl x) (hne.image _)).mp
          (hr.trans_eq (hnorm_W x))
      exact ⟨f, hf, hrf⟩
  intro f hf_ext
  have hfW := hsub_W hf_ext
  refine ⟨hfW.1, ?_⟩
  by_contra hnot_max
  rw [mem_maxSubsets_iff, not_and_or] at hnot_max
  have hnot_all := hnot_max.resolve_left (not_not.mpr hfW.2)
  push Not at hnot_all
  obtain ⟨B, hB, hsuppB, hBne⟩ := hnot_all
  obtain ⟨k, hkB, hk_not_supp⟩ :=
    Set.not_subset.mp fun h ↦ hBne (Subset.antisymm h hsuppB)
  have hfk0 : dualToSeq ℱ f k = 0 := not_not.mp hk_not_supp
  have hunion : Function.support (dualToSeq ℱ f) ∪ {k} ∈ cantorClosure ℱ :=
    cantorClosure_subset_mem (union_subset hsuppB (singleton_subset_iff.mpr hkB)) hB
  let g₁ := f + (1 : ℝ) • CombSpace.coordCLM ℱ k
  let g₂ := f + (-1 : ℝ) • CombSpace.coordCLM ℱ k
  have hg₁_ball := WSet_subset_closedBall Subset.rfl
    (add_smul_coordCLM_mem_WSet hfW hfk0 hunion (Or.inl rfl))
  have hg₂_ball := WSet_subset_closedBall Subset.rfl
    (add_smul_coordCLM_mem_WSet hfW hfk0 hunion (Or.inr rfl))
  have hf_seg : f ∈ openSegment ℝ g₁ g₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext x; simp only [g₁, g₂, add_apply, smul_apply, smul_eq_mul]; ring
  have hg₁_eq := (mem_extremePoints.mp hf_ext).2 g₁ hg₁_ball g₂ hg₂_ball hf_seg |>.1
  have h := congrFun (congrArg (dualToSeq ℱ) hg₁_eq) k
  simp [g₁, hfk0] at h

private theorem exists_norm_le_one_apply_gt_one {ℱ : Set (Set Ω)} [hℱ : IsFHC ℱ]
    {A : Set Ω} (hAne : A.Nonempty) {k : Ω} (hkA : k ∉ A)
    (hnot_cl : A ∪ {k} ∉ cantorClosure ℱ) {α : StrongDual ℝ (CombSpace ℱ)}
    (hαA : ∀ n ∈ A, |dualToSeq ℱ α n| = 1) (hαk : 0 < |dualToSeq ℱ α k|) :
    ∃ x : CombSpace ℱ, ‖x‖ ≤ 1 ∧ 1 < α x := by
  classical
  obtain ⟨n₀, hn₀⟩ := hAne
  rw [mem_cantorClosure_iff_finset] at hnot_cl
  push Not at hnot_cl
  obtain ⟨I, hI⟩ := hnot_cl
  let S : Finset Ω := insert n₀ (I.filter (· ∈ A))
  have hS_sub : (S : Set Ω) ⊆ A := fun j hj ↦
    (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hn₀) (fun h ↦ (Finset.mem_filter.mp h).2)
  have hkS : k ∉ S := fun hk ↦ hkA (hS_sub hk)
  have hSk_not_F : (S : Set Ω) ∪ {k} ∉ ℱ := fun hmem ↦ by
    let C : Set Ω := (I : Set Ω) ∩ (A ∪ {k})
    have hC_sub : C ⊆ (S : Set Ω) ∪ {k} := by
      rintro j ⟨hjI, hjA | hjk⟩
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hjI, hjA⟩))
      · exact Or.inr hjk
    obtain ⟨j, hjI, hj_iff⟩ := hI C (hℱ.subset_mem hC_sub hmem)
    exact hj_iff.elim (fun h ↦ h.2 h.1.2) (fun h ↦ h.1 ⟨hjI, h.2⟩)
  let T : Finset Ω := insert k S
  let sgn : Ω → ℝ := fun j ↦ if 0 ≤ dualToSeq ℱ α j then 1 else -1
  let cS : ℝ := (S.card : ℝ)
  have hcS_pos : 0 < cS :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨n₀, Finset.mem_insert_self _ _⟩)
  let x : CombSpace ℱ := ∑ j ∈ T, (sgn j / cS) • CombSpace.basisVec ℱ j
  refine ⟨x, ?_, ?_⟩
  · rw [CombSpace.norm_le_iff zero_le_one,
      combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ hℱ.finite hG)]
    refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
    have hnot_TF : ¬ T ⊆ F := fun hTF ↦ hSk_not_F <| hℱ.subset_mem (fun j hj ↦ hTF <|
      hj.elim Finset.mem_insert_of_mem fun hjk ↦ mem_singleton_iff.mp hjk ▸
        Finset.mem_insert_self k S) hF
    have hssub : F ∩ T ⊂ T :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
        fun heq ↦ hnot_TF (heq ▸ Finset.inter_subset_left)⟩
    have hcard_lt : (F ∩ T).card < S.card + 1 := by
      simpa [T, Finset.card_insert_of_notMem hkS] using Finset.card_lt_card hssub
    have hcard_le : ((F ∩ T).card : ℝ) ≤ cS := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hcard_lt)
    have hx_coord : ∀ j, |x j| = if j ∈ T then 1 / cS else 0 := fun j ↦ by
      simp only [x, CombSpace.sum_apply, CombSpace.smul_apply]
      by_cases hjT : j ∈ T
      · simp only [hjT, ↓reduceIte]
        rw [Finset.sum_eq_single j
          (fun m _ hmj ↦ by simp [CombSpace.basisVec_apply_of_ne ℱ hmj.symm])
          (fun hj' ↦ absurd hjT hj')]
        have hsgn : |sgn j| = 1 := by simp only [sgn]; split_ifs <;> simp
        rw [CombSpace.basisVec_apply_same, mul_one, abs_div, hsgn, abs_of_pos hcS_pos]
      · simp only [hjT, ↓reduceIte]
        rw [Finset.sum_eq_zero fun m hm ↦ by
          simp [CombSpace.basisVec_apply_of_ne ℱ (fun h : j = m ↦ hjT (h ▸ hm))], abs_zero]
    calc ∑ j ∈ F, |x j|
        = ∑ j ∈ F, (if j ∈ T then 1 / cS else 0) := Finset.sum_congr rfl fun j _ ↦ hx_coord j
      _ = ∑ _j ∈ F ∩ T, (1 / cS) := Finset.sum_ite_mem F T (fun _ ↦ 1 / cS)
      _ = ((F ∩ T).card : ℝ) / cS := by simp [div_eq_mul_inv]
      _ ≤ cS / cS := div_le_div_of_nonneg_right hcard_le hcS_pos.le
      _ = 1 := div_self hcS_pos.ne'
  · simp only [x, map_sum, map_smul, smul_eq_mul, ← dualToSeq_apply]
    have hterm : ∀ j, sgn j / cS * dualToSeq ℱ α j = |dualToSeq ℱ α j| / cS := fun j ↦ by
      simp only [sgn]; split_ifs with hj <;>
        [rw [abs_of_nonneg hj]; rw [abs_of_neg (not_le.mp hj)]] <;> ring
    simp_rw [hterm]
    rw [Finset.sum_insert hkS]
    have hsum_S : ∑ j ∈ S, |dualToSeq ℱ α j| / cS = 1 := by
      calc ∑ j ∈ S, |dualToSeq ℱ α j| / cS
          = ∑ _j ∈ S, (1 / cS) := Finset.sum_congr rfl fun j hj ↦ by rw [hαA j (hS_sub hj)]
        _ = cS / cS := by simp [cS, div_eq_mul_inv]
        _ = 1 := div_self hcS_pos.ne'
    have hpos : 0 < |dualToSeq ℱ α k| / cS := div_pos hαk hcS_pos
    linarith

private theorem WSet_maxSubsets_subset_extremePoints_closedBall_dual (ℱ : Set (Set Ω))
    [IsFHC ℱ] :
    WSet ℱ (maxSubsets (cantorClosure ℱ)) ⊆
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ (CombSpace ℱ)) 1) := by
  intro f hf
  rw [mem_extremePoints]
  refine ⟨WSet_subset_closedBall (maxSubsets_subset _) hf, fun α hα β hβ hf_seg ↦ ?_⟩
  rcases hf_seg with ⟨a, b, ha, hb, hab, hcomb⟩
  let σ : Ω → ℝ := dualToSeq ℱ f
  have hagree : ∀ n ∈ Function.support σ, dualToSeq ℱ α n = σ n := fun n hn ↦ by
    have hαn := abs_le.mp (abs_dualToSeq_le_one_of_mem_closedBall ℱ hα n)
    have hβn := abs_le.mp (abs_dualToSeq_le_one_of_mem_closedBall ℱ hβ n)
    have hlin : a * dualToSeq ℱ α n + b * dualToSeq ℱ β n = σ n := by
      simpa [σ, smul_eq_mul] using congrFun (congrArg (dualToSeq ℱ) hcomb) n
    have hσn := hf.1 n
    simp only [mem_insert_iff, mem_singleton_iff] at hσn
    rcases hσn with h1 | h0 | h1
    · have hσ_eq : σ n = -1 := h1; nlinarith
    · exact absurd h0 hn
    · have hσ_eq : σ n = 1 := h1; nlinarith
  have hα_eq : α = f := by
    by_contra hα_ne
    obtain ⟨k, hk_ne⟩ : ∃ k, dualToSeq ℱ α k ≠ σ k :=
      not_forall.mp fun h ↦ hα_ne (dualToSeq_injective ℱ (funext h))
    have hk_not_supp : k ∉ Function.support σ := fun hk ↦ hk_ne (hagree k hk)
    have hσk0 : σ k = 0 := not_not.mp hk_not_supp
    have hmax := mem_maxSubsets_iff.mp hf.2
    have hsupp_ne : (Function.support σ).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hemp ↦ singleton_ne_empty k <|
        hemp ▸ hmax.2 {k} (subset_cantorClosure ℱ (IsFHC.singleton_mem ℱ k))
          (hemp ▸ empty_subset {k})
    have hnot_cl : Function.support σ ∪ {k} ∉ cantorClosure ℱ := fun hmem ↦
      hk_not_supp (hmax.2 _ hmem subset_union_left ▸ mem_union_right _ (mem_singleton k))
    obtain ⟨x, hx_norm, hαx_gt⟩ := exists_norm_le_one_apply_gt_one hsupp_ne hk_not_supp hnot_cl
      (fun n hn ↦ hagree n hn ▸ abs_eq_one_of_mem_signedValues_ne_zero (hf.1 n) hn)
      (abs_pos.mpr (hσk0 ▸ hk_ne))
    have h1 : |α x| ≤ ‖α‖ * ‖x‖ := by simpa [Real.norm_eq_abs] using α.le_opNorm x
    have hαx_le : α x ≤ 1 := (le_abs_self _).trans <| h1.trans <|
      (mul_le_of_le_one_left (norm_nonneg x) (mem_closedBall_zero_iff.mp hα)).trans hx_norm
    linarith
  refine ⟨hα_eq, ?_⟩
  subst hα_eq
  have hb_eq : b • β = b • α := by
    calc b • β = (a • α + b • β) - a • α := (add_sub_cancel_left _ _).symm
      _ = (1 : ℝ) • α - a • α := by rw [hcomb, one_smul]
      _ = b • α := by rw [← hab, add_smul, add_sub_cancel_left]
  exact smul_right_injective _ hb.ne' hb_eq

/-- Combinatorial characterization of extreme points of the dual unit ball $B(X_{\mathcal{F}}^*)$:
$\mathrm{Ext}(B(X_{\mathcal{F}}^*)) = W(\max(\overline{\mathcal{F}}))$. -/
theorem extremePoints_closedBall_dual_eq (ℱ : Set (Set Ω)) [IsFHC ℱ] :
    Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℝ (CombSpace ℱ)) 1) =
      WSet ℱ (maxSubsets (cantorClosure ℱ)) :=
  Subset.antisymm (extremePoints_closedBall_dual_subset ℱ)
    (WSet_maxSubsets_subset_extremePoints_closedBall_dual ℱ)

end ExtremePoints

end Papers.arxiv_2404_01733
