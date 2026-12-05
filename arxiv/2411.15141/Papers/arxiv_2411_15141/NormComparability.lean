module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruba Prakash Biswas, Priti Sharma, Sandip
   Jana, Jens Schwaiger, "Comparability of Metrics and Norms in terms of Basis of Exponential
   Vector Space", arXiv:2411.15141, https://arxiv.org/abs/2411.15141. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2411_15141.ComparingFunction
public import Papers.arxiv_2411_15141.Defs
public import Papers.arxiv_2411_15141.MetricNormCarriers
public import Papers.arxiv_2411_15141.MetricNormEVS
public import Papers.arxiv_2411_15141.OrderlyBasis
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Metrizable.Basic

/-!
# Comparability of Norms on a Linear Space

Formalizes Section 6 of `arXiv:2411.15141` under standard Lean axioms:
- the infimum formula $C_f(g) = \inf_{x \neq 0} g(x) / f(x)$ for the comparing function on
  $\mathcal{N}(\mathcal{X})$ (`t:Cnorm`);
- existence of singleton bases $\{f\}$ of $\mathcal{N}(\mathcal{X}) \setminus \{O\}$ and
  non-primitive dimension $1$ when $\mathcal{X}$ is finite-dimensional and nontrivial;
- totally non-equivalent norms (`d:total`), their characterization via $C_f(g) = 0 = C_g(f)$
  (`t:total`), equivalence with orderly independence (`r:ordindpnorm`), and pairwise total
  non-equivalence of any basis of $\mathcal{N}(\mathcal{X}) \setminus \{O\}$ in the
  infinite-dimensional case;
- the infinite cardinal decomposition lemma (`l:card`), construction of $2^{\dim \mathcal{X}} \cdot
  \mathfrak{c}$ pairwise orderly independent (hence totally non-equivalent) weighted Hamel-basis
  supremum norms on any infinite-dimensional linear space (`t:pair`), and its corollaries for
  $\dim \mathcal{N}(\mathcal{X})$ and totally non-equivalent norm families.

## Main declarations

- `normOrZero_comparingFun_eq_sInf`: infimum formula for `comparingFun 𝕜 f g` on `NormOrZero 𝕜 X`
  (`t:Cnorm`).
- `normOrZero_le_mul_of_finiteDimensional`, `isEVSBasis_singleton_normOrZero_of_finiteDimensional`,
  `exists_isEVSBasis_normOrZero_of_finiteDimensional`: equivalence of norms and singleton bases
  on finite-dimensional spaces.
- `TotallyNonEquivalent`, `totallyNonEquivalent_iff_comparingFun_eq_zero`,
  `orderlyIndependent_iff_totallyNonEquivalent`, `isEVSBasis_pairwise_totallyNonEquivalent`:
  totally non-equivalent norms and their equivalence with orderly independence (`d:total`,
  `t:total`, `r:ordindpnorm`).
- `infinite_card_decomposition`: cardinal partition $A = B \sqcup \bigsqcup_{b \in B} (D_b \sqcup
  E_b)$ for any infinite type `A` (`l:card`).
- `weightedBasisNorm`, `norms_from_decomposition_orderlyIndependent`,
  `evsNonPrimitiveDim_normOrZero_ge_of_isGenerator_feasibleSet`,
  `exists_pairwise_totallyNonEquivalent_norms`: weighted Hamel-basis supremum norms,
  $2^{\mathrm{rank}\,\mathcal{X}} \cdot \mathfrak{c}$ pairwise orderly independent and totally
  non-equivalent norms (`t:pair` and Corollaries 1–2).
- `feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional`,
  `not_exists_isEVSBasis_normOrZero_of_not_finiteDimensional`: supplementary formalization theorems
  (via Hahn–Banach; not in `main.tex`) proving `Q(𝒩(𝒳)) = ∅` and basis nonexistence in
  infinite dimension.

## Source correspondence

- `main.tex` (lines 815–907): Theorem `t:Cnorm`, Theorem on
  finite-dimensional $\mathcal{N}(\mathcal{X})$, Definition `d:total`, Theorem `t:total`, Result
  `r:ordindpnorm`, Corollary on bases of infinite-dimensional $\mathcal{N}(\mathcal{X})$, Lemma
  `l:card`, Theorem `t:pair`, and Corollaries 1 and 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15141

open Cardinal Filter Function Topology
open scoped Pointwise

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
section NormComparingFunction

private theorem normOrZero_isZeroPrimitive {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] :
    IsZeroPrimitive 𝕜 (NormOrZero 𝕜 X) :=
  isZeroPrimitive_iff.mpr normOrZero_primitiveSet

private theorem normOrZero_isHomogeneousEVS {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] :
    IsHomogeneousEVS 𝕜 (NormOrZero 𝕜 X) :=
  isHomogeneousEVS_iff.mpr fun f => isHomogeneousElem_iff.mpr (normOrZero_homogeneous f)

private lemma not_finiteDimensional_nontrivial {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have : Subsingleton X := hsub
  have hemp : IsEmpty (Module.Free.ChooseBasisIndex 𝕜 X) :=
    ⟨fun i => (Module.Free.chooseBasis 𝕜 X).ne_zero i (Subsingleton.elim _ _)⟩
  exact hinf (Module.Finite.of_basis (Module.Free.chooseBasis 𝕜 X))

/-- On `NormOrZero 𝕜 X`, for any nonzero norm `f` and any `g`, the comparing function `C_f(g)`
equals `inf_{x ≠ 0} g(x) / f(x)` (`t:Cnorm`). -/
theorem normOrZero_comparingFun_eq_sInf {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {f : NormOrZero 𝕜 X} (hf : f ≠ 0) (g : NormOrZero 𝕜 X) :
    comparingFun 𝕜 f g = sInf {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = g x / f x} := by
  have : Nontrivial X := f.nontrivial_of_ne_zero hf
  let S : Set ℝ := {r : ℝ | ∃ x : X, x ≠ 0 ∧ r = g x / f x}
  have hS_ne : S.Nonempty := by
    rcases exists_ne (0 : X) with ⟨x₀, hx₀⟩
    exact ⟨g x₀ / f x₀, x₀, hx₀, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro r ⟨x, _, rfl⟩; exact div_nonneg (g.apply_nonneg x) (f.apply_nonneg x)⟩
  apply le_antisymm
  · rw [comparingFun_def]
    refine csSup_le ((comparingSpectrum_nonempty normOrZero_isZeroPrimitive f g).image norm) ?_
    rintro r ⟨α, hα, rfl⟩
    refine le_csInf hS_ne ?_
    rintro q ⟨x, hx, rfl⟩
    exact (le_div_iff₀ (f.pos_of_ne_zero hf hx)).mpr (mem_comparingSpectrum.mp hα x)
  · set s : ℝ := sInf S
    have hs_nonneg : 0 ≤ s := Real.sInf_nonneg <| by
      rintro r ⟨x, _, rfl⟩; exact div_nonneg (g.apply_nonneg x) (f.apply_nonneg x)
    have hs_spec : (s : 𝕜) ∈ comparingSpectrum 𝕜 f g := by
      rw [mem_comparingSpectrum]; intro x
      by_cases hx : x = 0
      · subst hx; simp
      · have hmul : s * f x ≤ g x :=
          (le_div_iff₀ (f.pos_of_ne_zero hf hx)).mp (csInf_le hS_bdd ⟨x, hx, rfl⟩)
        simpa [RCLike.norm_ofReal, abs_of_nonneg hs_nonneg] using hmul
    have hs_norm : ‖(s : 𝕜)‖ = s := by rw [RCLike.norm_ofReal, abs_of_nonneg hs_nonneg]
    calc
      s = ‖(s : 𝕜)‖ := hs_norm.symm
      _ ≤ comparingFun 𝕜 f g := by
        rw [comparingFun_def]
        exact le_csSup (comparingSpectrum_bddAbove hf g) ⟨(s : 𝕜), hs_spec, rfl⟩

end NormComparingFunction

section WeightedBasisNorms

private noncomputable def posWeight {ι : Type*} (w : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if 0 < w i then w i else 1

private lemma posWeight_pos {ι : Type*} (w : ι → ℝ) (i : ι) : 0 < posWeight w i := by
  classical
  simp only [posWeight]
  split_ifs with h
  · exact h
  · exact zero_lt_one

private lemma posWeight_eq_of_pos {ι : Type*} {w : ι → ℝ} (hw : ∀ i : ι, 0 < w i) (i : ι) :
    posWeight w i = w i := by
  classical
  simp [posWeight, hw i]

private noncomputable def weightedBasisNormVal {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (b : Module.Basis ι 𝕜 X) (w : ι → ℝ) (x : X) : ℝ := by
  classical
  exact (insert 0 ((b.repr x).support.image (fun i => posWeight w i * ‖b.repr x i‖))).max'
    (Finset.insert_nonempty 0 _)

private lemma weightedBasisNormVal_nonneg {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (b : Module.Basis ι 𝕜 X) (w : ι → ℝ) (x : X) :
    0 ≤ weightedBasisNormVal b w x := by
  classical
  exact Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

private lemma term_le_weightedBasisNormVal {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (b : Module.Basis ι 𝕜 X) (w : ι → ℝ) (x : X) (i : ι) :
    posWeight w i * ‖b.repr x i‖ ≤ weightedBasisNormVal b w x := by
  classical
  dsimp [weightedBasisNormVal]
  by_cases hi : i ∈ (b.repr x).support
  · exact Finset.le_max'
      (insert (0 : ℝ) ((b.repr x).support.image (fun j => posWeight w j * ‖b.repr x j‖)))
      (posWeight w i * ‖b.repr x i‖)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
  · rw [Finsupp.notMem_support_iff] at hi; rw [hi, norm_zero, mul_zero]
    exact Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self 0 _)

private lemma weightedBasisNormVal_le {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (b : Module.Basis ι 𝕜 X) (w : ι → ℝ) (x : X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : ι, posWeight w i * ‖b.repr x i‖ ≤ C) :
    weightedBasisNormVal b w x ≤ C := by
  classical
  dsimp [weightedBasisNormVal]
  refine Finset.max'_le _ (Finset.insert_nonempty (0 : ℝ) _) _ fun r hr => ?_
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact hC
  · rcases Finset.mem_image.mp hr' with ⟨i, _, rfl⟩; exact h i

/-- Weighted supremum norm `‖x‖_w = sup_{i} w(i) * ‖b.repr x i‖` induced by a Hamel basis `b` and
positive weights `w : ι → ℝ` (Section 6, Theorem `t:pair`). -/
noncomputable def weightedBasisNorm (𝕜 : Type*) {X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (b : Module.Basis ι 𝕜 X) (w : ι → ℝ) : NormOrZero 𝕜 X where
  toSeminorm :=
    { toFun := weightedBasisNormVal b w
      map_zero' := le_antisymm
        (weightedBasisNormVal_le b w 0 le_rfl fun _ => by simp)
        (weightedBasisNormVal_nonneg b w 0)
      add_le' := fun x y => by
        refine weightedBasisNormVal_le b w (x + y)
          (add_nonneg (weightedBasisNormVal_nonneg b w x) (weightedBasisNormVal_nonneg b w y))
          fun i => ?_
        have htri : ‖b.repr (x + y) i‖ ≤ ‖b.repr x i‖ + ‖b.repr y i‖ := by
          rw [map_add, Finsupp.add_apply]; exact norm_add_le _ _
        calc
          posWeight w i * ‖b.repr (x + y) i‖
            ≤ posWeight w i * (‖b.repr x i‖ + ‖b.repr y i‖) :=
              mul_le_mul_of_nonneg_left htri (posWeight_pos w i).le
          _ = posWeight w i * ‖b.repr x i‖ + posWeight w i * ‖b.repr y i‖ := mul_add _ _ _
          _ ≤ weightedBasisNormVal b w x + weightedBasisNormVal b w y :=
              add_le_add (term_le_weightedBasisNormVal b w x i)
                (term_le_weightedBasisNormVal b w y i)
      neg' := fun x => by
        have hterm : ∀ i : ι, posWeight w i * ‖b.repr (-x) i‖ = posWeight w i * ‖b.repr x i‖ :=
          fun _ => by simp
        exact le_antisymm
          (weightedBasisNormVal_le b w (-x) (weightedBasisNormVal_nonneg b w x) fun i =>
            hterm i ▸ term_le_weightedBasisNormVal b w x i)
          (weightedBasisNormVal_le b w x (weightedBasisNormVal_nonneg b w (-x)) fun i =>
            (hterm i).symm ▸ term_le_weightedBasisNormVal b w (-x) i)
      smul' := fun a x => by
        apply le_antisymm
        · refine weightedBasisNormVal_le b w (a • x)
            (mul_nonneg (norm_nonneg a) (weightedBasisNormVal_nonneg b w x)) fun i => ?_
          have hmul : posWeight w i * ‖b.repr (a • x) i‖ =
              ‖a‖ * (posWeight w i * ‖b.repr x i‖) := by
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]; ring
          rw [hmul]
          exact mul_le_mul_of_nonneg_left (term_le_weightedBasisNormVal b w x i) (norm_nonneg a)
        · by_cases ha : a = 0
          · subst ha
            simpa [zero_smul] using weightedBasisNormVal_nonneg b w 0
          · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
            refine (le_div_iff₀' hpos).mp ?_
            refine weightedBasisNormVal_le b w x
              (div_nonneg (weightedBasisNormVal_nonneg b w (a • x)) hpos.le) fun i => ?_
            refine (le_div_iff₀' hpos).mpr ?_
            have hmul : ‖a‖ * (posWeight w i * ‖b.repr x i‖) =
                posWeight w i * ‖b.repr (a • x) i‖ := by
              rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]; ring
            rw [hmul]; exact term_le_weightedBasisNormVal b w (a • x) i }
  zero_or_eq_zero' := by
    right; intro x hx; apply b.repr.injective; ext i
    rw [map_zero, Finsupp.zero_apply]
    have hle : posWeight w i * ‖b.repr x i‖ ≤ 0 :=
      (term_le_weightedBasisNormVal b w x i).trans_eq hx
    have heq0 : posWeight w i * ‖b.repr x i‖ = 0 :=
      le_antisymm hle (mul_nonneg (posWeight_pos w i).le (norm_nonneg _))
    exact norm_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left (posWeight_pos w i).ne')

private lemma weightedBasisNormVal_le_of_pos {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (b : Module.Basis ι 𝕜 X) {w : ι → ℝ} (hw : ∀ i : ι, 0 < w i) (x : X)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i : ι, w i * ‖b.repr x i‖ ≤ C) :
    weightedBasisNorm 𝕜 b w x ≤ C :=
  weightedBasisNormVal_le b w x hC fun i => by
    rw [posWeight_eq_of_pos hw i]; exact h i

theorem weightedBasisNorm_basis_of_pos {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (b : Module.Basis ι 𝕜 X) {w : ι → ℝ} (hw : ∀ i : ι, 0 < w i) (i : ι) :
    weightedBasisNorm 𝕜 b w (b i) = w i := by
  classical
  apply le_antisymm
  · refine weightedBasisNormVal_le_of_pos b hw (b i) (hw i).le fun j => ?_
    rw [b.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, (hw i).le]
  · have h := term_le_weightedBasisNormVal b w (b i) i
    change posWeight w i * ‖b.repr (b i) i‖ ≤ weightedBasisNorm 𝕜 b w (b i) at h
    rw [posWeight_eq_of_pos hw i, b.repr_self, Finsupp.single_eq_same, norm_one, mul_one] at h
    exact h

theorem weightedBasisNorm_ne_zero {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Nontrivial X] (b : Module.Basis ι 𝕜 X) (w : ι → ℝ) :
    weightedBasisNorm 𝕜 b w ≠ 0 := by
  rcases b.index_nonempty with ⟨i₀⟩
  intro h0
  have hle : posWeight w i₀ * ‖b.repr (b i₀) i₀‖ ≤ weightedBasisNorm 𝕜 b w (b i₀) :=
    term_le_weightedBasisNormVal b w (b i₀) i₀
  rw [b.repr_self, Finsupp.single_eq_same, norm_one, mul_one, h0, NormOrZero.zero_apply] at hle
  exact not_lt_of_ge hle (posWeight_pos w i₀)

end WeightedBasisNorms

section FiniteDimensionalNorms

private structure NormedWrap {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (f : NormOrZero 𝕜 X) where
  val : X

private instance {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (f : NormOrZero 𝕜 X) :
    Zero (NormedWrap f) := ⟨⟨0⟩⟩

private instance {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (f : NormOrZero 𝕜 X) :
    Add (NormedWrap f) := ⟨fun x y => ⟨x.val + y.val⟩⟩

private instance {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (f : NormOrZero 𝕜 X) :
    Neg (NormedWrap f) := ⟨fun x => ⟨-x.val⟩⟩

private instance {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (f : NormOrZero 𝕜 X) :
    SMul 𝕜 (NormedWrap f) := ⟨fun a x => ⟨a • x.val⟩⟩

private instance {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (f : NormOrZero 𝕜 X) :
    AddCommGroup (NormedWrap f) where
  add_assoc a b c := congrArg NormedWrap.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg NormedWrap.mk (zero_add a.val)
  add_zero a := congrArg NormedWrap.mk (add_zero a.val)
  neg_add_cancel a := congrArg NormedWrap.mk (neg_add_cancel a.val)
  add_comm a b := congrArg NormedWrap.mk (add_comm a.val b.val)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private instance {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (f : NormOrZero 𝕜 X) :
    Module 𝕜 (NormedWrap f) where
  one_smul a := congrArg NormedWrap.mk (one_smul 𝕜 a.val)
  mul_smul r s a := congrArg NormedWrap.mk (mul_smul r s a.val)
  smul_zero r := congrArg NormedWrap.mk (smul_zero r)
  smul_add r a b := congrArg NormedWrap.mk (smul_add r a.val b.val)
  add_smul r s a := congrArg NormedWrap.mk (add_smul r s a.val)
  zero_smul a := congrArg NormedWrap.mk (zero_smul 𝕜 a.val)

private noncomputable def normedWrapLinearEquiv {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (f : NormOrZero 𝕜 X) : NormedWrap f ≃ₗ[𝕜] X where
  toFun := NormedWrap.val
  invFun := NormedWrap.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[instance_reducible]
private noncomputable def normedWrapNormedAddCommGroup {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {f : NormOrZero 𝕜 X} (hf : f ≠ 0) :
    NormedAddCommGroup (NormedWrap f) where
  norm x := f x.val
  dist x y := f (x.val - y.val)
  dist_self x := by simp
  dist_comm x y := f.map_sub_rev x.val y.val
  dist_triangle x y z := by
    calc
      f (x.val - z.val) = f ((x.val - y.val) + (y.val - z.val)) := by abel_nf
      _ ≤ f (x.val - y.val) + f (y.val - z.val) := f.map_add_le _ _
  edist_dist _ _ := rfl
  dist_eq x y := by
    change f (x.val - y.val) = f (-x.val + y.val)
    rw [← f.map_neg_eq]
    congr 1
    abel
  eq_of_dist_eq_zero {x y} h :=
    congrArg NormedWrap.mk (sub_eq_zero.mp (f.eq_zero_of_apply_eq_zero hf h))

@[instance_reducible]
private noncomputable def normedWrapNormedSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {f : NormOrZero 𝕜 X} (hf : f ≠ 0) :
    @NormedSpace 𝕜 (NormedWrap f) _ (normedWrapNormedAddCommGroup hf).toSeminormedAddCommGroup :=
  @NormedSpace.mk 𝕜 (NormedWrap f) _ (normedWrapNormedAddCommGroup hf).toSeminormedAddCommGroup
    inferInstance fun a x => by
      change f (a • x.val) ≤ ‖a‖ * f x.val
      exact (f.map_smul_eq_mul a x.val).le

/-- On a finite-dimensional space over `𝕜`, any nonzero norm `g` is bounded above by a positive
scalar multiple of any nonzero norm `f` (Section 6, Theorem L823). -/
theorem normOrZero_le_mul_of_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [FiniteDimensional 𝕜 X] {f g : NormOrZero 𝕜 X} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : X, g x ≤ c * f x := by
  let _ : NormedAddCommGroup (NormedWrap f) := normedWrapNormedAddCommGroup hf
  let _ : NormedSpace 𝕜 (NormedWrap f) := normedWrapNormedSpace hf
  let _ : NormedAddCommGroup (NormedWrap g) := normedWrapNormedAddCommGroup hg
  let _ : NormedSpace 𝕜 (NormedWrap g) := normedWrapNormedSpace hg
  have : FiniteDimensional 𝕜 (NormedWrap f) :=
    (normedWrapLinearEquiv f).symm.finiteDimensional
  let e : NormedWrap f ≃L[𝕜] NormedWrap g :=
    ((normedWrapLinearEquiv f).trans (normedWrapLinearEquiv g).symm).toContinuousLinearEquiv
  rcases e.toContinuousLinearMap.bound with ⟨C, hC_pos, hbound⟩
  exact ⟨C, hC_pos, fun x => hbound ⟨x⟩⟩

/-- On a finite-dimensional space over `𝕜`, every singleton `{f}` of a nonzero norm `f` is an
exponential vector space basis of `NormOrZero 𝕜 X \ {0}` (Section 6, Theorem L823). -/
theorem isEVSBasis_singleton_normOrZero_of_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [FiniteDimensional 𝕜 X] {f : NormOrZero 𝕜 X} (hf : f ≠ 0) :
    IsEVSBasis 𝕜 ({f} : Set (NormOrZero 𝕜 X)) := by
  have hf_np : f ∈ nonPrimitiveSet (NormOrZero 𝕜 X) := by
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff]; exact hf
  have hsub : ({f} : Set (NormOrZero 𝕜 X)) ⊆ nonPrimitiveSet (NormOrZero 𝕜 X) :=
    Set.singleton_subset_iff.mpr hf_np
  refine isEVSBasis_iff.mpr ⟨setOrderlyIndependent_iff.mpr ⟨hsub, Set.pairwise_singleton _ _⟩, ?_⟩
  refine IsGenerator.of_forall_exists_testingSet hsub fun g hg => ?_
  have hg_ne : g ≠ 0 := by
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at hg; exact hg
  rcases normOrZero_le_mul_of_finiteDimensional hg_ne hf with ⟨c, hc_pos, hle⟩
  refine ⟨f, Set.mem_singleton f, mem_testingSet.mpr ?_⟩
  refine ⟨(c⁻¹ : 𝕜), inv_ne_zero (RCLike.ofReal_ne_zero.mpr hc_pos.ne'), 0,
    zero_mem_primitiveSpace (K := 𝕜), fun x => ?_⟩
  simp only [add_zero, NormOrZero.smul_apply, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos]
  exact (inv_mul_le_iff₀ hc_pos).mpr (hle x)

/-- On any finite-dimensional linear space `X` over `𝕜`, `NormOrZero 𝕜 X \ {0}` has a basis
(Section 6, Theorem L823). -/
theorem exists_isEVSBasis_of_finiteDimensional (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [FiniteDimensional 𝕜 X] :
    ∃ B : Set (NormOrZero 𝕜 X), IsEVSBasis 𝕜 B := by
  by_cases hnt : Nontrivial X
  · let f₀ : NormOrZero 𝕜 X :=
      weightedBasisNorm 𝕜 (Module.Free.chooseBasis 𝕜 X) (fun _ => 1)
    exact ⟨{f₀}, isEVSBasis_singleton_normOrZero_of_finiteDimensional
      (weightedBasisNorm_ne_zero (Module.Free.chooseBasis 𝕜 X) (fun _ => 1))⟩
  · refine ⟨∅, isEVSBasis_iff.mpr ⟨setOrderlyIndependent_iff.mpr
      ⟨Set.empty_subset _, Set.pairwise_empty _⟩, IsGenerator.of_forall_exists_testingSet
      (Set.empty_subset _) fun f hf => ?_⟩⟩
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at hf
    exact absurd (f.nontrivial_of_ne_zero hf) hnt

/-- If `X` is finite-dimensional and nontrivial over `𝕜`, then every nonzero norm `f` forms a
singleton basis `{f}` of `NormOrZero 𝕜 X \ {0}`, a basis exists, and `evsNonPrimitiveDim` equals
`1` (Section 6, Theorem L823). -/
theorem exists_isEVSBasis_normOrZero_of_finiteDimensional (𝕜 X : Type*) [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [FiniteDimensional 𝕜 X] [Nontrivial X] :
    (∀ f : NormOrZero 𝕜 X, f ≠ 0 → IsEVSBasis 𝕜 ({f} : Set (NormOrZero 𝕜 X))) ∧
      (∃ B : Set (NormOrZero 𝕜 X), IsEVSBasis 𝕜 B) ∧
      evsNonPrimitiveDim 𝕜 (NormOrZero 𝕜 X) = 1 := by
  have hall : ∀ f : NormOrZero 𝕜 X, f ≠ 0 → IsEVSBasis 𝕜 ({f} : Set (NormOrZero 𝕜 X)) :=
    fun _ hf => isEVSBasis_singleton_normOrZero_of_finiteDimensional hf
  let f₀ : NormOrZero 𝕜 X :=
    weightedBasisNorm 𝕜 (Module.Free.chooseBasis 𝕜 X) (fun _ => 1)
  have hf₀ : f₀ ≠ 0 := weightedBasisNorm_ne_zero (Module.Free.chooseBasis 𝕜 X) (fun _ => 1)
  have hB₀ : IsEVSBasis 𝕜 ({f₀} : Set (NormOrZero 𝕜 X)) := hall f₀ hf₀
  refine ⟨hall, ⟨{f₀}, hB₀⟩, ?_⟩
  rw [evsNonPrimitiveDim_eq_card_of_isEVSBasis hB₀, Cardinal.mk_singleton]

end FiniteDimensionalNorms

section TotallyNonEquivalentNorms

/-- Two nonzero norms `f, g ∈ 𝒩(𝒳)` are totally non-equivalent if the topologies they induce on
`𝒳` are incomparable (`d:total`). -/
def TotallyNonEquivalent {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (f g : NormOrZero 𝕜 X) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ ¬ (f.inducedTopology ≤ g.inducedTopology) ∧
    ¬ (g.inducedTopology ≤ f.inducedTopology)

@[simp]
theorem totallyNonEquivalent_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {f g : NormOrZero 𝕜 X} :
    TotallyNonEquivalent f g ↔
      f ≠ 0 ∧ g ≠ 0 ∧ ¬ (f.inducedTopology ≤ g.inducedTopology) ∧
        ¬ (g.inducedTopology ≤ f.inducedTopology) :=
  Iff.rfl

private lemma inducedTopology_le_iff_comparingFun_pos {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {f g : NormOrZero 𝕜 X} (hf : f ≠ 0) (hg : g ≠ 0) :
    g.inducedTopology ≤ f.inducedTopology ↔ 0 < comparingFun 𝕜 f g := by
  have : Nontrivial X := f.nontrivial_of_ne_zero hf
  constructor
  · intro hle
    let U : Set X := {y : X | f (y - 0) < 1}
    have hUf : U ∈ @nhds X f.inducedTopology 0 :=
      f.mem_nhds_inducedTopology.mpr ⟨1, zero_lt_one, fun _ hy => hy⟩
    rcases g.mem_nhds_inducedTopology.mp (nhds_mono hle hUf) with ⟨ε, hε_pos, hε_sub⟩
    have hle_sInf : ε / 2 ≤ comparingFun 𝕜 f g := by
      rw [normOrZero_comparingFun_eq_sInf hf g]
      rcases exists_ne (0 : X) with ⟨x₀, hx₀⟩
      refine le_csInf ⟨g x₀ / f x₀, x₀, hx₀, rfl⟩ ?_
      rintro r ⟨x, hx, rfl⟩
      have hgx_pos : 0 < g x := g.pos_of_ne_zero hg hx
      have hfx_pos : 0 < f x := f.pos_of_ne_zero hf hx
      set c : ℝ := ε / (2 * g x)
      have hc_pos : 0 < c := div_pos hε_pos (mul_pos zero_lt_two hgx_pos)
      have hcg : g ((c : 𝕜) • x - 0) < ε := by
        rw [sub_zero, g.map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc_pos]
        have hmul : c * g x = ε / 2 := by dsimp [c]; field_simp [hgx_pos.ne']
        rw [hmul]; exact half_lt_self hε_pos
      have hcf : f ((c : 𝕜) • x) < 1 := by simpa [U] using hε_sub ((c : 𝕜) • x) hcg
      rw [f.map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc_pos] at hcf
      have hdiv1 : ε * f x / (2 * g x) < 1 := by
        simpa [c, div_mul_eq_mul_div] using hcf
      have hmul2 : ε * f x < 2 * g x := (div_lt_one (mul_pos zero_lt_two hgx_pos)).mp hdiv1
      exact (div_le_div_iff₀ zero_lt_two hfx_pos).mpr (by linarith)
    exact lt_of_lt_of_le (half_pos hε_pos) hle_sInf
  · intro hc_pos
    have hsmul : (comparingFun 𝕜 f g : 𝕜) • f ≤ g :=
      comparingFun_smul_le normOrZero_isZeroPrimitive hf
        (isHomogeneousEVS_iff.mp normOrZero_isHomogeneousEVS f) g
    refine le_of_nhds_le_nhds fun x s hs => ?_
    rcases f.mem_nhds_inducedTopology.mp hs with ⟨ε, hε_pos, hε_sub⟩
    refine g.mem_nhds_inducedTopology.mpr ⟨comparingFun 𝕜 f g * ε, mul_pos hc_pos hε_pos, ?_⟩
    intro y hy
    apply hε_sub
    have hle_y : comparingFun 𝕜 f g * f (y - x) ≤ g (y - x) := by
      simpa [NormOrZero.smul_apply, RCLike.norm_ofReal, abs_of_nonneg hc_pos.le] using
        hsmul (y - x)
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle_y hy) hc_pos.le

/-- Two nonzero norms `f, g ∈ 𝒩(𝒳)` are totally non-equivalent if and only if
`C_f(g) = 0` and `C_g(f) = 0` (`t:total`). -/
theorem totallyNonEquivalent_iff_comparingFun_eq_zero {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {f g : NormOrZero 𝕜 X} (hf : f ≠ 0) (hg : g ≠ 0) :
    TotallyNonEquivalent f g ↔ comparingFun 𝕜 f g = 0 ∧ comparingFun 𝕜 g f = 0 := by
  rw [totallyNonEquivalent_iff, inducedTopology_le_iff_comparingFun_pos hg hf,
    inducedTopology_le_iff_comparingFun_pos hf hg]
  refine ⟨fun ⟨_, _, h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨hf, hg, by simp [h2], by simp [h1]⟩⟩
  exact ⟨le_antisymm (not_lt.mp h2) (comparingFun_nonneg f g),
    le_antisymm (not_lt.mp h1) (comparingFun_nonneg g f)⟩

/-- Two nonzero norms on a linear space are orderly independent if and only if they are totally
non-equivalent (`r:ordindpnorm`). -/
theorem orderlyIndependent_iff_totallyNonEquivalent {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {f g : NormOrZero 𝕜 X} (hf : f ≠ 0) (hg : g ≠ 0) :
    OrderlyIndependent 𝕜 f g ↔ TotallyNonEquivalent f g :=
  (orderlyIndependent_iff_comparingFun_eq_zero normOrZero_isZeroPrimitive
    normOrZero_isHomogeneousEVS hf hg).trans
    (totallyNonEquivalent_iff_comparingFun_eq_zero hf hg).symm

/-- Every basis `B` of `𝒩(𝒳) \ {O}` consists of pairwise totally non-equivalent norms
(generalizing Section 6, Corollary L848 without requiring infinite dimension). -/
theorem isEVSBasis_pairwise_totallyNonEquivalent {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {B : Set (NormOrZero 𝕜 X)} (hB : IsEVSBasis 𝕜 B) :
    B.Pairwise TotallyNonEquivalent := by
  rcases setOrderlyIndependent_iff.mp (isEVSBasis_iff.mp hB).1 with ⟨hB_sub, hB_pair⟩
  intro f hf g hg hfg
  have hf0 : f ≠ 0 := by
    have hmem := hB_sub hf
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at hmem; exact hmem
  have hg0 : g ≠ 0 := by
    have hmem := hB_sub hg
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at hmem; exact hmem
  exact (orderlyIndependent_iff_totallyNonEquivalent hf0 hg0).mp (hB_pair hf hg hfg)

end TotallyNonEquivalentNorms

section InfiniteCardinalDecomposition

/-- Any infinite type `A` decomposes as a disjoint union `A = B ⊔ ⋃_{b ∈ B} (D b ⊔ E b)` with
`B ≠ univ`, `#B = #A`, and each `D b`, `E b` countably infinite (`l:card`). -/
theorem infinite_card_decomposition {A : Type*} [Infinite A] :
    ∃ (B : Set A) (D E : B → Set A),
      B ≠ Set.univ ∧
      #B = #A ∧
      (∀ b : B, #(D b) = ℵ₀ ∧ #(E b) = ℵ₀) ∧
      (∀ b : B, Disjoint B (D b) ∧ Disjoint B (E b) ∧ Disjoint (D b) (E b)) ∧
      (∀ b₁ b₂ : B, Disjoint (D b₁) (E b₂)) ∧
      Pairwise (Disjoint on D) ∧
      Pairwise (Disjoint on E) ∧
      Set.univ = B ∪ (⋃ b : B, D b ∪ E b) := by
  have hcard_eq : #A = #(A ⊕ (A × ℕ × Bool)) := by
    have hAle : ℵ₀ ≤ #A := Cardinal.aleph0_le_mk A
    have h2 : (ℵ₀ : Cardinal) * 2 = ℵ₀ :=
      (mul_two ℵ₀).trans (Cardinal.add_eq_self le_rfl)
    calc
      #A = #A + #A := (Cardinal.add_eq_self hAle).symm
      _ = #A + ℵ₀ * #A := by rw [Cardinal.aleph0_mul_eq hAle]
      _ = #A + (ℵ₀ * 2) * #A := by rw [h2]
      _ = #A + #A * (ℵ₀ * 2) := by rw [mul_comm (ℵ₀ * 2) #A]
      _ = #(A ⊕ (A × ℕ × Bool)) := by simp [Cardinal.mk_sum, Cardinal.mk_prod]
  let e : A ≃ A ⊕ (A × ℕ × Bool) := Classical.choice (Cardinal.eq.mp hcard_eq)
  let B : Set A := {x : A | ∃ a : A, e x = Sum.inl a}
  let φ : B ≃ A :=
    { toFun := fun b => match e b.1 with | Sum.inl a => a | Sum.inr _ => b.1
      invFun := fun a => ⟨e.symm (Sum.inl a), ⟨a, e.apply_symm_apply _⟩⟩
      left_inv := fun b => by
        rcases b.2 with ⟨a, ha⟩
        apply Subtype.ext
        dsimp only
        rw [ha]
        exact ha ▸ e.symm_apply_apply b.1
      right_inv := fun a => by dsimp only; rw [e.apply_symm_apply] }
  let D : B → Set A := fun b => Set.range (fun n : ℕ => e.symm (Sum.inr (φ b, n, false)))
  let E : B → Set A := fun b => Set.range (fun n : ℕ => e.symm (Sum.inr (φ b, n, true)))
  refine ⟨B, D, E, ?_, Cardinal.mk_congr φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro huniv
    rcases (inferInstance : Nonempty A) with ⟨a₀⟩
    have hmem : e.symm (Sum.inr (a₀, 0, false)) ∈ B := by rw [huniv]; trivial
    rcases hmem with ⟨a, ha⟩; rw [e.apply_symm_apply] at ha; cases ha
  · intro b
    have hinjD : Function.Injective (fun n : ℕ => e.symm (Sum.inr (φ b, n, false))) := by
      intro m n hmn; have h1 := e.symm.injective hmn
      injection h1 with h2; injection h2 with _ h3; injection h3
    have hinjE : Function.Injective (fun n : ℕ => e.symm (Sum.inr (φ b, n, true))) := by
      intro m n hmn; have h1 := e.symm.injective hmn
      injection h1 with h2; injection h2 with _ h3; injection h3
    refine ⟨?_, ?_⟩
    · dsimp only [D]
      have hcardD := Cardinal.mk_range_eq_of_injective hinjD
      rw [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] at hcardD
      exact hcardD
    · dsimp only [E]
      have hcardE := Cardinal.mk_range_eq_of_injective hinjE
      rw [Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0] at hcardE
      exact hcardE
  · intro b
    refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
    · rintro x ⟨a, ha⟩ ⟨n, rfl⟩; rw [e.apply_symm_apply] at ha; cases ha
    · rintro x ⟨a, ha⟩ ⟨n, rfl⟩; rw [e.apply_symm_apply] at ha; cases ha
    · rintro x ⟨m, rfl⟩ ⟨n, hn⟩; have h1 := e.symm.injective hn
      injection h1 with h2; injection h2 with _ h3; injection h3 with _ hbool; cases hbool
  · intro b₁ b₂; refine Set.disjoint_left.mpr ?_
    rintro x ⟨m, rfl⟩ ⟨n, hn⟩; have h1 := e.symm.injective hn
    injection h1 with h2; injection h2 with _ h3; injection h3 with _ hbool; cases hbool
  · intro b₁ b₂ hne; refine Set.disjoint_left.mpr ?_
    rintro x ⟨m, rfl⟩ ⟨n, hn⟩; have h1 := e.symm.injective hn
    injection h1 with h2; injection h2 with hφ _; exact hne (φ.injective hφ.symm)
  · intro b₁ b₂ hne; refine Set.disjoint_left.mpr ?_
    rintro x ⟨m, rfl⟩ ⟨n, hn⟩; have h1 := e.symm.injective hn
    injection h1 with h2; injection h2 with hφ _; exact hne (φ.injective hφ.symm)
  · ext x; simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_iUnion]
    cases hx : e x with
    | inl a => exact Or.inl ⟨a, hx⟩
    | inr p =>
        rcases p with ⟨a, n, bflag⟩; refine Or.inr ⟨φ.symm a, ?_⟩
        cases bflag
        · left; exact ⟨n, by simp only [φ.apply_symm_apply, ← hx, e.symm_apply_apply]⟩
        · right; exact ⟨n, by simp only [φ.apply_symm_apply, ← hx, e.symm_apply_apply]⟩

end InfiniteCardinalDecomposition

section InfiniteDimensionalNorms

private lemma mk_proper_nonempty_subsets {B : Type*} [Infinite B] :
    #{C : Set B // C.Nonempty ∧ C ≠ Set.univ} = 2 ^ #B := by
  let F : Set (Set B) := {∅, Set.univ}
  have hF_lt : #F < ℵ₀ := Cardinal.lt_aleph0_iff_finite.mpr (Set.toFinite F)
  have hSet_inf : Infinite (Set B) := Infinite.of_injective _ Set.singleton_injective
  have hcompl_eq : (Fᶜ : Set (Set B)) = {C : Set B | C.Nonempty ∧ C ≠ Set.univ} := by
    ext C; simp [F, Set.nonempty_iff_ne_empty]
  have hsum : #(Fᶜ : Set (Set B)) + #F = #(Set B) := by
    rw [add_comm]; exact Cardinal.mk_sum_compl F
  have hFc_inf : ℵ₀ ≤ #(Fᶜ : Set (Set B)) := by
    by_contra hlt; rw [not_le] at hlt
    have hsum_lt := Cardinal.add_lt_aleph0 hlt hF_lt
    rw [hsum] at hsum_lt; exact not_lt_of_ge (Cardinal.aleph0_le_mk (Set B)) hsum_lt
  have hFc_eq : #(Fᶜ : Set (Set B)) = #(Set B) := by
    rw [← hsum]; exact (Cardinal.add_eq_left hFc_inf (hF_lt.le.trans hFc_inf)).symm
  change #{C : Set B | C.Nonempty ∧ C ≠ Set.univ} = 2 ^ #B
  rw [← hcompl_eq, hFc_eq, Cardinal.mk_set]

private lemma mem_submodule_of_quotient_norm_eq_zero {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X))
    {x : X} (hq0 : ‖(Submodule.Quotient.mk x : X ⧸ W)‖ = 0) : x ∈ W :=
  (hW.mem_iff_infDist_zero ⟨0, W.zero_mem⟩).mpr
    ((QuotientAddGroup.norm_mk (S := W.toAddSubgroup) x).symm.trans hq0)

private lemma dual_geom_summable (k : ℕ) (c : ℝ) :
    Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + k) * c) := by
  have h : Summable (fun n : ℕ => ((2 : ℝ)⁻¹ ^ k * c) * (2 : ℝ)⁻¹ ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left _
  exact h.congr fun n => by rw [pow_add]; ring

private lemma dual_series_summable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (φ : ℕ → StrongDual 𝕜 X) (hφ_le : ∀ (n : ℕ) (x : X), ‖φ n x‖ ≤ ‖x‖)
    (x : X) :
    Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_left (hφ_le n x) (by positivity))
    (dual_geom_summable 2 ‖x‖)

private lemma dual_tsum_geom : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2)) = 1 / 2 := by
  have hshift : (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2)) =
      fun n : ℕ => ((2 : ℝ)⁻¹ ^ 2) * ((2 : ℝ)⁻¹ ^ n) := by
    ext n; rw [← pow_add, add_comm]
  rw [hshift, tsum_mul_left, ← one_div, tsum_geometric_two]
  norm_num

private lemma eq_zero_of_quotient_norm_eq_zero_of_dual_dense {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X))
    (d : ℕ → W) (hd : DenseRange d) (φ : ℕ → StrongDual 𝕜 X)
    (hφ_le : ∀ (n : ℕ) (x : X), ‖φ n x‖ ≤ ‖x‖)
    (hφ_val : ∀ n : ℕ, φ n (d n : X) = ‖(d n : X)‖) {x : X}
    (hq0 : ‖(Submodule.Quotient.mk x : X ⧸ W)‖ = 0) (hφ0 : ∀ n : ℕ, φ n x = 0) :
    x = 0 := by
  have hxW : x ∈ W := mem_submodule_of_quotient_norm_eq_zero W hW hq0
  have hx_norm0 : ‖x‖ = 0 := by
    apply le_antisymm _ (norm_nonneg x)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases Metric.mem_closure_iff.mp (hd ⟨x, hxW⟩) (ε / 2) (half_pos hε) with
      ⟨_, ⟨k, rfl⟩, hdist⟩
    have hdk : ‖x - (d k : X)‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hdist
    have hdk' : ‖(d k : X) - x‖ < ε / 2 := by rwa [norm_sub_rev]
    have hdn_le : ‖(d k : X)‖ ≤ ‖(d k : X) - x‖ := by
      calc
        ‖(d k : X)‖ = ‖φ k (d k : X)‖ := by
          rw [hφ_val k, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        _ = ‖φ k ((d k : X) - x)‖ := by rw [map_sub, hφ0 k, sub_zero]
        _ ≤ ‖(d k : X) - x‖ := hφ_le k _
    calc
      ‖x‖ = ‖(x - (d k : X)) + (d k : X)‖ := by abel_nf
      _ ≤ ‖x - (d k : X)‖ + ‖(d k : X)‖ := norm_add_le _ _
      _ ≤ ‖x - (d k : X)‖ + ‖(d k : X) - x‖ := add_le_add le_rfl hdn_le
      _ ≤ ε / 2 + ε / 2 := add_le_add hdk.le hdk'.le
      _ = ε := add_halves ε
  exact norm_eq_zero.mp hx_norm0

private noncomputable def dualQuotientNorm {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X)) (d : ℕ → W)
    (hd : DenseRange d) (φ : ℕ → StrongDual 𝕜 X) (hφ_le : ∀ (n : ℕ) (x : X), ‖φ n x‖ ≤ ‖x‖)
    (hφ_val : ∀ n : ℕ, φ n (d n : X) = ‖(d n : X)‖) : NormOrZero 𝕜 X where
  toSeminorm :=
    { toFun := fun x =>
        (1 / 2) * ‖(Submodule.Quotient.mk x : X ⧸ W)‖ + ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖
      map_zero' := by simp
      add_le' := fun x y => by
        have hq : ‖(Submodule.Quotient.mk (x + y) : X ⧸ W)‖ ≤
            ‖(Submodule.Quotient.mk x : X ⧸ W)‖ + ‖(Submodule.Quotient.mk y : X ⧸ W)‖ := by
          rw [Submodule.Quotient.mk_add]; exact norm_add_le _ _
        have hterm : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n (x + y)‖ ≤
            (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖ + (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n y‖ := fun n => by
          rw [map_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        have hts := (Summable.tsum_le_tsum hterm (dual_series_summable φ hφ_le (x + y))
          ((dual_series_summable φ hφ_le x).add (dual_series_summable φ hφ_le y))).trans_eq
          (Summable.tsum_add (dual_series_summable φ hφ_le x) (dual_series_summable φ hφ_le y))
        linarith
      neg' := fun x => by simp [Submodule.Quotient.mk_neg]
      smul' := fun a x => by
        have hq : ‖(Submodule.Quotient.mk (a • x) : X ⧸ W)‖ =
            ‖a‖ * ‖(Submodule.Quotient.mk x : X ⧸ W)‖ := by
          rw [Submodule.Quotient.mk_smul, norm_smul]
        have hterm : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n (a • x)‖ =
            ‖a‖ * ((2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖) := fun n => by
          rw [map_smul, norm_smul]; ring
        simp_rw [hq, hterm]; rw [tsum_mul_left]; ring }
  zero_or_eq_zero' := by
    right; intro x hx
    change (1 / 2 : ℝ) * ‖(Submodule.Quotient.mk x : X ⧸ W)‖ +
      ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖ = 0 at hx
    have hq_nn : 0 ≤ (1 / 2 : ℝ) * ‖(Submodule.Quotient.mk x : X ⧸ W)‖ := by positivity
    have hs_nn : 0 ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖ :=
      tsum_nonneg fun _ => by positivity
    have hq0 : ‖(Submodule.Quotient.mk x : X ⧸ W)‖ = 0 := by linarith
    have hs0 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖) = 0 := by linarith
    have hφ0 : ∀ n : ℕ, φ n x = 0 := fun n => by
      have hle_sum : (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖ ≤ 0 := by
        calc
          (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖ ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) * ‖φ k x‖ :=
            (dual_series_summable φ hφ_le x).le_tsum n fun k _ => by positivity
          _ = 0 := hs0
      have heq0 : (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖ = 0 := le_antisymm hle_sum (by positivity)
      have hc_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 2) := by positivity
      exact norm_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hc_pos.ne')
    exact eq_zero_of_quotient_norm_eq_zero_of_dual_dense W hW d hd φ hφ_le hφ_val hq0 hφ0

private lemma dualQuotientNorm_apply {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X)) (d : ℕ → W)
    (hd : DenseRange d) (φ : ℕ → StrongDual 𝕜 X) (hφ_le : ∀ (n : ℕ) (x : X), ‖φ n x‖ ≤ ‖x‖)
    (hφ_val : ∀ n : ℕ, φ n (d n : X) = ‖(d n : X)‖) (x : X) :
    dualQuotientNorm W hW d hd φ hφ_le hφ_val x =
      (1 / 2) * ‖(Submodule.Quotient.mk x : X ⧸ W)‖ + ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖ :=
  rfl

private lemma dualQuotientNorm_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X)) (d : ℕ → W)
    (hd : DenseRange d) (φ : ℕ → StrongDual 𝕜 X) (hφ_le : ∀ (n : ℕ) (x : X), ‖φ n x‖ ≤ ‖x‖)
    (hφ_val : ∀ n : ℕ, φ n (d n : X) = ‖(d n : X)‖) (x : X) :
    dualQuotientNorm W hW d hd φ hφ_le hφ_val x ≤ ‖x‖ := by
  have hq : ‖(Submodule.Quotient.mk x : X ⧸ W)‖ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le W x
  have hsum : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x‖) ≤
      ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖x‖ :=
    Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hφ_le n x) (by positivity))
      (dual_series_summable φ hφ_le x) (dual_geom_summable 2 ‖x‖)
  rw [tsum_mul_right, dual_tsum_geom] at hsum
  rw [dualQuotientNorm_apply]
  linarith

private lemma dualQuotientNorm_ne_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (W : Submodule 𝕜 X) (hW : IsClosed (W : Set X)) (d : ℕ → W)
    (hd : DenseRange d) (φ : ℕ → StrongDual 𝕜 X) (hφ_le : ∀ (n : ℕ) (x : X), ‖φ n x‖ ≤ ‖x‖)
    (hφ_val : ∀ n : ℕ, φ n (d n : X) = ‖(d n : X)‖) {x₀ : X} (hx₀ : x₀ ≠ 0) :
    dualQuotientNorm W hW d hd φ hφ_le hφ_val ≠ 0 := by
  intro h0
  apply hx₀
  have hval : dualQuotientNorm W hW d hd φ hφ_le hφ_val x₀ = 0 := by
    rw [h0, NormOrZero.zero_apply]
  rw [dualQuotientNorm_apply] at hval
  have hq_nn : 0 ≤ (1 / 2 : ℝ) * ‖(Submodule.Quotient.mk x₀ : X ⧸ W)‖ := by positivity
  have hs_nn : 0 ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x₀‖ :=
    tsum_nonneg fun _ => by positivity
  have hq0 : ‖(Submodule.Quotient.mk x₀ : X ⧸ W)‖ = 0 := by linarith
  have hs0 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x₀‖) = 0 := by linarith
  have hφ0 : ∀ n : ℕ, φ n x₀ = 0 := fun n => by
    have hle_sum : (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x₀‖ ≤ 0 := by
      calc
        (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x₀‖ ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) * ‖φ k x₀‖ :=
          (dual_series_summable φ hφ_le x₀).le_tsum n fun k _ => by positivity
        _ = 0 := hs0
    have heq0 : (2 : ℝ)⁻¹ ^ (n + 2) * ‖φ n x₀‖ = 0 := le_antisymm hle_sum (by positivity)
    have hc_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 2) := by positivity
    exact norm_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hc_pos.ne')
  exact eq_zero_of_quotient_norm_eq_zero_of_dual_dense W hW d hd φ hφ_le hφ_val hq0 hφ0

private lemma exists_incomparable_lower_norm {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) (f : NormOrZero 𝕜 X)
    (hf_eq : ∀ x : X, f x = ‖x‖) :
    f ∉ feasibleSet 𝕜 (NormOrZero 𝕜 X) := by
  let ι := Module.Free.ChooseBasisIndex 𝕜 X
  let b := Module.Free.chooseBasis 𝕜 X
  have hι_inf : Infinite ι := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin; exact hinf (Module.Finite.of_basis b)
  let u : ℕ ↪ ι := Infinite.natEmbedding ι
  let e : ℕ → X := fun n => b (u n)
  have he_li : LinearIndependent 𝕜 e := b.linearIndependent.comp u u.injective
  let V : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range e)
  let W : Submodule 𝕜 X := V.topologicalClosure
  have hW_closed : IsClosed (W : Set X) := V.isClosed_topologicalClosure
  have hW_sep : TopologicalSpace.SeparableSpace W :=
    (Set.countable_range e).isSeparable.span.closure.separableSpace
  have hW_ne : Nonempty W := ⟨0⟩
  let d : ℕ → W := (TopologicalSpace.exists_dense_seq W).choose
  have hd_dense : DenseRange d := (TopologicalSpace.exists_dense_seq W).choose_spec
  have hex_dual : ∀ n : ℕ, ∃ φ : StrongDual 𝕜 X, ‖φ‖ ≤ 1 ∧ φ (d n : X) = ‖(d n : X)‖ := by
    intro n
    by_cases hdn : ‖(d n : X)‖ = 0
    · exact ⟨0, by simp, by simp [hdn]⟩
    · rcases exists_dual_vector 𝕜 (d n : X) hdn with ⟨φ, hφ_norm, hφ_val⟩
      exact ⟨φ, hφ_norm.le, hφ_val⟩
  let φ : ℕ → StrongDual 𝕜 X := fun n => (hex_dual n).choose
  have hφ_norm : ∀ n : ℕ, ‖φ n‖ ≤ 1 := fun n => (hex_dual n).choose_spec.1
  have hφ_val : ∀ n : ℕ, φ n (d n : X) = ‖(d n : X)‖ := fun n => (hex_dual n).choose_spec.2
  have hφ_le : ∀ (n : ℕ) (x : X), ‖φ n x‖ ≤ ‖x‖ := fun n x => by
    have h := ContinuousLinearMap.le_of_opNorm_le (φ n) (hφ_norm n) x
    rwa [one_mul] at h
  let g : NormOrZero 𝕜 X := dualQuotientNorm W hW_closed d hd_dense φ hφ_le hφ_val
  have hg_ne0 : g ≠ 0 := dualQuotientNorm_ne_zero W hW_closed d hd_dense φ hφ_le hφ_val
    (he_li.ne_zero 0)
  have hg_np : g ∈ nonPrimitiveSet (NormOrZero 𝕜 X) := by
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff]; exact hg_ne0
  intro hfeas
  have hmem := (mem_feasibleSet.mp hfeas).2 g hg_np fun x =>
    (dualQuotientNorm_le W hW_closed d hd_dense φ hφ_le hφ_val x).trans_eq (hf_eq x).symm
  rcases mem_testingSet.mp hmem with ⟨α, hα, p, hp0, hle⟩
  rw [normOrZero_primitiveSpace, Set.mem_singleton_iff] at hp0; subst hp0
  rcases exists_pow_lt_of_lt_one (norm_pos_iff.mpr hα) (by norm_num : (2 : ℝ)⁻¹ < 1) with ⟨N, hN⟩
  let L : (Fin (N + 1) → 𝕜) →ₗ[𝕜] (Fin N → 𝕜) :=
    { toFun := fun a k => (φ k) (∑ j : Fin (N + 1), a j • e j.1)
      map_add' := fun _ _ => by ext k; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext k; simp [mul_smul, Finset.mul_sum] }
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  rcases (Submodule.ne_bot_iff _).mp hker with ⟨a, ha_ker, ha_ne⟩
  let z : X := ∑ j : Fin (N + 1), a j • e j.1
  have hz_ne : z ≠ 0 := fun hz0 => ha_ne (funext fun j =>
    Fintype.linearIndependent_iff.mp (he_li.comp Fin.val Fin.val_injective) a hz0 j)
  have hz_W : z ∈ W := Submodule.le_topologicalClosure V
    (Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ (Submodule.subset_span ⟨j.1, rfl⟩))
  have hq_z : (Submodule.Quotient.mk z : X ⧸ W) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hz_W
  have hfin0 : (∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (k + 2) * ‖φ k z‖) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hk0 : (φ k) z = 0 := congrFun (LinearMap.mem_ker.mp ha_ker) ⟨k, Finset.mem_range.mp hk⟩
      rw [hk0, norm_zero, mul_zero]
  have htail_le : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N + 2) * ‖φ (k + N) z‖) ≤
      (2 : ℝ)⁻¹ ^ (N + 1) * ‖z‖ := by
    have hsum_tail : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 2) * ‖φ (k + N) z‖) := by
      have hs := (dual_series_summable φ hφ_le z).comp_injective (add_left_injective N)
      exact hs.congr fun k => by simp [add_assoc, add_comm N 2]
    have hsum_geom : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 2) * ‖z‖) :=
      (dual_geom_summable (N + 2) ‖z‖).congr fun k => by ring_nf
    have hle_t := Summable.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (hφ_le (k + N) z) (by positivity))
      hsum_tail hsum_geom
    have hgeom_tail : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N + 2) * ‖z‖) = (2 : ℝ)⁻¹ ^ (N + 1) * ‖z‖ := by
      have hrew : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + N + 2) * ‖z‖) =
          fun k : ℕ => ((2 : ℝ)⁻¹ ^ (N + 2) * ‖z‖) * ((2 : ℝ)⁻¹ ^ k) := by
        ext k; rw [show k + N + 2 = (N + 2) + k by omega, pow_add]; ring
      rw [hrew, tsum_mul_left, ← one_div, tsum_geometric_two, pow_succ']; ring
    exact hle_t.trans_eq hgeom_tail
  have hgz_le : g z ≤ (2 : ℝ)⁻¹ ^ (N + 1) * f z := by
    rw [dualQuotientNorm_apply, hq_z, norm_zero, mul_zero, zero_add,
      ← (dual_series_summable φ hφ_le z).sum_add_tsum_nat_add N, hfin0, zero_add]
    calc
      (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + N + 2) * ‖φ (k + N) z‖) ≤ (2 : ℝ)⁻¹ ^ (N + 1) * ‖z‖ := htail_le
      _ = (2 : ℝ)⁻¹ ^ (N + 1) * f z := by rw [hf_eq z]
  have hαz : ‖α‖ * f z ≤ g z := by simpa [NormOrZero.smul_apply] using hle z
  have hf_pos : 0 < f z := f.pos_of_ne_zero (fun hf0 =>
    hz_ne (norm_eq_zero.mp ((hf_eq z).symm.trans (by rw [hf0, NormOrZero.zero_apply])))) hz_ne
  have hlt_strict : (2 : ℝ)⁻¹ ^ (N + 1) * f z < ‖α‖ * f z :=
    mul_lt_mul_of_pos_right (lt_trans (by
      rw [pow_succ']; nlinarith [pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) N]) hN) hf_pos
  linarith

/-- Supplementary formalization theorem (proved via Hahn–Banach; not in `main.tex`): on any
infinite-dimensional linear space `𝒳` over `𝕜`, the feasible set `Q(𝒩(𝒳))` is empty, showing
that the generating proviso in Section 6 Corollary 1 (`main.tex:892`) never holds. -/
theorem feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    feasibleSet 𝕜 (NormOrZero 𝕜 X) = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hfeas
  have hf : f ≠ 0 := by
    have hmem := (mem_feasibleSet.mp hfeas).1
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at hmem
    exact hmem
  let _ : NormedAddCommGroup (NormedWrap f) := normedWrapNormedAddCommGroup hf
  let _ : NormedSpace 𝕜 (NormedWrap f) := normedWrapNormedSpace hf
  let e : NormedWrap f ≃ₗ[𝕜] X := normedWrapLinearEquiv f
  have hinfW : ¬ FiniteDimensional 𝕜 (NormedWrap f) := fun hfin =>
    hinf (let _ := hfin; e.finiteDimensional)
  let fW : NormOrZero 𝕜 (NormedWrap f) :=
    { toSeminorm :=
        { toFun := fun x => f x.val
          map_zero' := f.map_zero'
          add_le' := fun x y => f.map_add_le x.val y.val
          neg' := fun x => f.map_neg_eq x.val
          smul' := fun a x => f.map_smul_eq_mul a x.val }
      zero_or_eq_zero' := Or.inr fun x hx =>
        congrArg NormedWrap.mk (f.eq_zero_of_apply_eq_zero hf hx) }
  have hfW_ne : fW ≠ 0 := by
    intro h0; apply hf; ext x
    have hval : fW ⟨x⟩ = 0 := by rw [h0, NormOrZero.zero_apply]
    change f x = 0 at hval
    rw [NormOrZero.zero_apply]
    exact hval
  let back : NormOrZero 𝕜 (NormedWrap f) → NormOrZero 𝕜 X := fun g =>
    { toSeminorm :=
        { toFun := fun x => g ⟨x⟩
          map_zero' := g.map_zero'
          add_le' := fun x y => g.map_add_le ⟨x⟩ ⟨y⟩
          neg' := fun x => g.map_neg_eq ⟨x⟩
          smul' := fun a x => g.map_smul_eq_mul a ⟨x⟩ }
      zero_or_eq_zero' := by
        by_cases hg : g = 0
        · left; ext x; change g ⟨x⟩ = (0 : Seminorm 𝕜 X) x
          rw [hg, NormOrZero.zero_apply]; rfl
        · right; intro x hx
          exact congrArg NormedWrap.val (g.eq_zero_of_apply_eq_zero hg hx) }
  have hfW_feas : fW ∈ feasibleSet 𝕜 (NormOrZero 𝕜 (NormedWrap f)) := by
    refine mem_feasibleSet.mpr ⟨by
      rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff]
      exact hfW_ne, fun gW hgW hgW_le => ?_⟩
    have hgW_ne : gW ≠ 0 := by
      rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at hgW
      exact hgW
    have hback_ne : back gW ≠ 0 := by
      intro h0; apply hgW_ne; ext ⟨x⟩
      have hval : back gW x = 0 := by rw [h0, NormOrZero.zero_apply]
      change gW ⟨x⟩ = 0 at hval
      rw [NormOrZero.zero_apply]
      exact hval
    have hback_np : back gW ∈ nonPrimitiveSet (NormOrZero 𝕜 X) := by
      rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff]
      exact hback_ne
    have hback_le : back gW ≤ f := fun x => hgW_le ⟨x⟩
    rcases mem_testingSet.mp ((mem_feasibleSet.mp hfeas).2 (back gW) hback_np hback_le) with
      ⟨α, hα, p, hp0, hle⟩
    rw [normOrZero_primitiveSpace, Set.mem_singleton_iff] at hp0
    subst hp0
    refine mem_testingSet.mpr ⟨α, hα, 0, zero_mem_primitiveSpace (K := 𝕜), fun ⟨x⟩ => ?_⟩
    have hx := hle x
    change ‖α‖ * f x + 0 ≤ gW ⟨x⟩ at hx
    rw [NormOrZero.add_apply, NormOrZero.zero_apply, NormOrZero.smul_apply]
    exact hx
  exact exists_incomparable_lower_norm hinfW fW (fun _ => rfl) hfW_feas

/-- Supplementary formalization theorem (not in `main.tex`, deduced from
`feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional`): on any infinite-dimensional linear
space `𝒳` over `𝕜`, `𝒩(𝒳) \ {O}` has no basis. -/
theorem not_exists_isEVSBasis_normOrZero_of_not_finiteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    ¬ ∃ B : Set (NormOrZero 𝕜 X), IsEVSBasis 𝕜 B := by
  have hnt : Nontrivial X := not_finiteDimensional_nontrivial hinf
  let f₀ : NormOrZero 𝕜 X :=
    weightedBasisNorm 𝕜 (Module.Free.chooseBasis 𝕜 X) (fun _ => 1)
  have hne : (nonPrimitiveSet (NormOrZero 𝕜 X)).Nonempty := by
    refine ⟨f₀, ?_⟩
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff]
    exact weightedBasisNorm_ne_zero (Module.Free.chooseBasis 𝕜 X) (fun _ => 1)
  rintro ⟨B, hB⟩
  exact feasibleSet_eq_empty_not_isEVSBasis hne
    (feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional hinf) B hB

private lemma infinite_of_card_eq_two_pow_rank_mul_continuum.{u} {𝕜 : Type*} {X : Type u}
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] {𝒜 : Set (NormOrZero 𝕜 X)}
    (h𝒜_card : #𝒜 = 2 ^ Module.rank 𝕜 X * 𝔠) : Infinite 𝒜 :=
  Cardinal.infinite_iff.mpr <| by
    rw [h𝒜_card]
    have h1 : (ℵ₀ : Cardinal.{u}) ≤ (𝔠 : Cardinal.{u}) := by
      simpa using Cardinal.aleph0_le_continuum
    have h2 : (1 : Cardinal.{u}) ≤ 2 ^ Module.rank 𝕜 X := by
      calc
        (1 : Cardinal.{u}) = (2 : Cardinal.{u}) ^ (0 : Cardinal.{u}) := (Cardinal.power_zero 2).symm
        _ ≤ 2 ^ Module.rank 𝕜 X :=
          Cardinal.power_le_power_left (by norm_num) zero_le
    calc
      (ℵ₀ : Cardinal.{u}) = 1 * ℵ₀ := (one_mul _).symm
      _ ≤ 2 ^ Module.rank 𝕜 X * 𝔠 := mul_le_mul' h2 h1

/-- On an infinite-dimensional linear space `𝒳` over `𝕜`, there exists a pairwise orderly
independent subset `𝒜 ⊆ 𝒩(𝒳) \ {O}` of cardinality `2 ^ Module.rank 𝕜 X * 𝔠`, and at least
`2 ^ Module.rank 𝕜 X * 𝔠` distinct pairs of orderly independent norms on `𝒳` (`t:pair`). -/
theorem norms_from_decomposition_orderlyIndependent.{u} (𝕜 : Type*) (X : Type u) [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    (∃ 𝒜 : Set (NormOrZero 𝕜 X),
      SetOrderlyIndependent 𝕜 𝒜 ∧
      #𝒜 = 2 ^ Module.rank 𝕜 X * 𝔠) ∧
    2 ^ Module.rank 𝕜 X * 𝔠 ≤
      #{p : NormOrZero 𝕜 X × NormOrZero 𝕜 X |
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ OrderlyIndependent 𝕜 p.1 p.2} := by
  classical
  have hnt : Nontrivial X := not_finiteDimensional_nontrivial hinf
  let ι := Module.Free.ChooseBasisIndex 𝕜 X
  let b := Module.Free.chooseBasis 𝕜 X
  have hι_inf : Infinite ι := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin; exact hinf (Module.Finite.of_basis b)
  rcases infinite_card_decomposition (A := ι) with
    ⟨B, D, E, hB_ne_univ, hB_card, hDE_card, hDE_disj_B, hDE_disj, hD_pair, hE_pair, huniv_eq⟩
  have hB_inf : Infinite B := Cardinal.infinite_iff.mpr (hB_card ▸ Cardinal.aleph0_le_mk ι)
  let dEnum : ∀ t : B, ULift.{u} ℕ ≃ D t := fun t =>
    Classical.choice (Cardinal.eq.mp (by simp [(hDE_card t).1]))
  let eEnum : ∀ t : B, ULift.{u} ℕ ≃ E t := fun t =>
    Classical.choice (Cardinal.eq.mp (by simp [(hDE_card t).2]))
  let d : B → ℕ → ι := fun t n => (dEnum t ⟨n⟩).1
  let e : B → ℕ → ι := fun t n => (eEnum t ⟨n⟩).1
  let Param := {C : Set B // C.Nonempty ∧ C ≠ Set.univ} × ULift.{u} (Set.Ioi (1 : ℝ))
  let wOf : Param → ι → ℝ := fun p x =>
    if hxD : ∃ t : B, x ∈ D t then
      if hxD.choose ∈ p.1.1 then
        p.2.down.1 ^ (((dEnum hxD.choose).symm ⟨x, hxD.choose_spec⟩).down : ℕ)
      else 1
    else if hxE : ∃ t : B, x ∈ E t then
      if hxE.choose ∈ p.1.1 then
        (p.2.down.1 ^ (((eEnum hxE.choose).symm ⟨x, hxE.choose_spec⟩).down : ℕ))⁻¹
      else 1
    else 1
  have hwOf_pos : ∀ (p : Param) (x : ι), 0 < wOf p x := fun p x => by
    dsimp [wOf]
    have hγ : 0 < p.2.down.1 := lt_trans zero_lt_one p.2.down.2
    split_ifs <;> positivity
  have hwOf_d : ∀ (p : Param) (t : B) (n : ℕ),
      wOf p (d t n) = if t ∈ p.1.1 then p.2.down.1 ^ n else 1 := fun p t n => by
    have h1 : ∃ t' : B, d t n ∈ D t' := ⟨t, (dEnum t ⟨n⟩).2⟩
    have hbranch : ∀ (t' : B) (ht' : d t n ∈ D t'),
        (if t' ∈ p.1.1 then p.2.down.1 ^ (((dEnum t').symm ⟨d t n, ht'⟩).down : ℕ) else 1) =
          if t ∈ p.1.1 then p.2.down.1 ^ n else 1 := by
      intro t' ht'
      have ht_eq : t' = t := by
        by_contra hne
        exact Set.disjoint_left.mp (hD_pair hne) ht' (dEnum t ⟨n⟩).2
      subst t'
      have hback : (⟨d t n, ht'⟩ : D t) = dEnum t ⟨n⟩ := rfl
      rw [hback, Equiv.symm_apply_apply]
    dsimp only [wOf]
    rw [dite_eq_left h1]
    exact hbranch h1.choose h1.choose_spec
  have hwOf_e : ∀ (p : Param) (t : B) (n : ℕ),
      wOf p (e t n) = if t ∈ p.1.1 then (p.2.down.1 ^ n)⁻¹ else 1 := fun p t n => by
    have hnoD : ¬ ∃ t' : B, e t n ∈ D t' := by
      rintro ⟨t', ht'⟩
      exact Set.disjoint_left.mp (hDE_disj t' t) ht' (eEnum t ⟨n⟩).2
    have h2 : ∃ t' : B, e t n ∈ E t' := ⟨t, (eEnum t ⟨n⟩).2⟩
    have hbranch : ∀ (t' : B) (ht' : e t n ∈ E t'),
        (if t' ∈ p.1.1 then (p.2.down.1 ^ (((eEnum t').symm ⟨e t n, ht'⟩).down : ℕ))⁻¹ else 1) =
          if t ∈ p.1.1 then (p.2.down.1 ^ n)⁻¹ else 1 := by
      intro t' ht'
      have ht_eq : t' = t := by
        by_contra hne
        exact Set.disjoint_left.mp (hE_pair hne) ht' (eEnum t ⟨n⟩).2
      subst t'
      have hback : (⟨e t n, ht'⟩ : E t) = eEnum t ⟨n⟩ := rfl
      rw [hback, Equiv.symm_apply_apply]
    dsimp only [wOf]
    rw [dite_eq_right hnoD, dite_eq_left h2]
    exact hbranch h2.choose h2.choose_spec
  let Φ : Param → NormOrZero 𝕜 X := fun p => weightedBasisNorm 𝕜 b (wOf p)
  have hΦ_ne0 : ∀ p : Param, Φ p ≠ 0 := fun p => weightedBasisNorm_ne_zero b (wOf p)
  have hΦ_ind : ∀ {p₁ p₂ : Param}, p₁ ≠ p₂ → OrderlyIndependent 𝕜 (Φ p₁) (Φ p₂) := by
    suffices hdir : ∀ {p₁ p₂ : Param},
        ((∃ t : B, t ∈ p₁.1.1 ∧ t ∉ p₂.1.1) ∨ (p₁.1 = p₂.1 ∧ p₂.2.down.1 < p₁.2.down.1)) →
        OrderlyIndependent 𝕜 (Φ p₁) (Φ p₂) by
      intro p₁ p₂ hpne
      by_cases hC : p₁.1 = p₂.1
      · have hγne : p₂.2.down.1 ≠ p₁.2.down.1 := fun h =>
          hpne (Prod.ext hC (ULift.ext (Subtype.ext h.symm)))
        rcases lt_or_gt_of_ne hγne with hlt | hgt
        · exact hdir (Or.inr ⟨hC, hlt⟩)
        · exact orderlyIndependent_comm.mp (hdir (Or.inr ⟨hC.symm, hgt⟩))
      · have hset_ne : p₁.1.1 ≠ p₂.1.1 := fun h => hC (Subtype.ext h)
        by_cases hex1 : ∃ t : B, t ∈ p₁.1.1 ∧ t ∉ p₂.1.1
        · exact hdir (Or.inl hex1)
        · push Not at hex1
          have hex2 : ∃ t : B, t ∈ p₂.1.1 ∧ t ∉ p₁.1.1 := by
            by_contra hno2; push Not at hno2; exact hset_ne (Set.Subset.antisymm hex1 hno2)
          exact orderlyIndependent_comm.mp (hdir (Or.inl hex2))
    intro p₁ p₂ hcase
    rw [orderlyIndependent_iff_comparingFun_eq_zero normOrZero_isZeroPrimitive
      normOrZero_isHomogeneousEVS (hΦ_ne0 p₁) (hΦ_ne0 p₂)]
    have hzero_of_tendsto : ∀ {f g : NormOrZero 𝕜 X} (hf : f ≠ 0) (u : ℕ → X),
        (∀ n : ℕ, u n ≠ 0) → Tendsto (fun n : ℕ => g (u n) / f (u n)) atTop (𝓝 0) →
        comparingFun 𝕜 f g = 0 := by
      intro f g hf u hu hlim
      apply le_antisymm _ (comparingFun_nonneg f g)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      rcases (Metric.tendsto_atTop.mp hlim ε hε) with ⟨N, hN⟩
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (g.apply_nonneg _) (f.apply_nonneg _))]
        at hdist
      have hsInf_le : comparingFun 𝕜 f g ≤ g (u N) / f (u N) := by
        rw [normOrZero_comparingFun_eq_sInf hf g]
        refine csInf_le ⟨0, ?_⟩ ⟨u N, hu N, rfl⟩
        rintro r ⟨x, _, rfl⟩; exact div_nonneg (g.apply_nonneg x) (f.apply_nonneg x)
      exact hsInf_le.trans hdist.le
    rcases hcase with ⟨t, ht1, ht2⟩ | ⟨hC_eq, hγ_lt⟩
    · have ht1' : t ∈ p₁.1.1 := ht1
      have ht2' : t ∉ p₂.1.1 := ht2
      have hγ₁_pos : 0 < p₁.2.down.1 := zero_lt_one.trans p₁.2.down.2
      refine ⟨hzero_of_tendsto (hΦ_ne0 p₁) (fun n => b (d t n)) (fun _ => b.ne_zero _) ?_,
        hzero_of_tendsto (hΦ_ne0 p₂) (fun n => b (e t n)) (fun _ => b.ne_zero _) ?_⟩
      · have hratio : (fun n : ℕ => Φ p₂ (b (d t n)) / Φ p₁ (b (d t n))) =
            fun n : ℕ => (p₁.2.down.1⁻¹) ^ n := by
          ext n
          change weightedBasisNorm 𝕜 b (wOf p₂) (b (d t n)) /
            weightedBasisNorm 𝕜 b (wOf p₁) (b (d t n)) = _
          rw [weightedBasisNorm_basis_of_pos b (hwOf_pos p₂) (d t n),
            weightedBasisNorm_basis_of_pos b (hwOf_pos p₁) (d t n), hwOf_d, hwOf_d]
          simp only [ht1', ht2', ↓reduceIte, one_div, inv_pow]
        rw [hratio]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ p₁.2.down.2)
      · have hratio : (fun n : ℕ => Φ p₁ (b (e t n)) / Φ p₂ (b (e t n))) =
            fun n : ℕ => (p₁.2.down.1⁻¹) ^ n := by
          ext n
          change weightedBasisNorm 𝕜 b (wOf p₁) (b (e t n)) /
            weightedBasisNorm 𝕜 b (wOf p₂) (b (e t n)) = _
          rw [weightedBasisNorm_basis_of_pos b (hwOf_pos p₁) (e t n),
            weightedBasisNorm_basis_of_pos b (hwOf_pos p₂) (e t n), hwOf_e, hwOf_e]
          simp only [ht1', ht2', ↓reduceIte, div_one, inv_pow]
        rw [hratio]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ p₁.2.down.2)
    · rcases p₁.1.2.1 with ⟨t, ht1⟩
      have ht1' : t ∈ p₁.1.1 := ht1
      have ht2' : t ∈ p₂.1.1 := by rwa [← hC_eq]
      have hγ₁_pos : 0 < p₁.2.down.1 := zero_lt_one.trans p₁.2.down.2
      have hγ₂_pos : 0 < p₂.2.down.1 := zero_lt_one.trans p₂.2.down.2
      have hratio_lt : p₂.2.down.1 / p₁.2.down.1 < 1 := (div_lt_one hγ₁_pos).mpr hγ_lt
      refine ⟨hzero_of_tendsto (hΦ_ne0 p₁) (fun n => b (d t n)) (fun _ => b.ne_zero _) ?_,
        hzero_of_tendsto (hΦ_ne0 p₂) (fun n => b (e t n)) (fun _ => b.ne_zero _) ?_⟩
      · have hratio : (fun n : ℕ => Φ p₂ (b (d t n)) / Φ p₁ (b (d t n))) =
            fun n : ℕ => (p₂.2.down.1 / p₁.2.down.1) ^ n := by
          ext n
          change weightedBasisNorm 𝕜 b (wOf p₂) (b (d t n)) /
            weightedBasisNorm 𝕜 b (wOf p₁) (b (d t n)) = _
          rw [weightedBasisNorm_basis_of_pos b (hwOf_pos p₂) (d t n),
            weightedBasisNorm_basis_of_pos b (hwOf_pos p₁) (d t n), hwOf_d, hwOf_d]
          simp only [ht1', ht2', ↓reduceIte, div_pow]
        rw [hratio]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
      · have hratio : (fun n : ℕ => Φ p₁ (b (e t n)) / Φ p₂ (b (e t n))) =
            fun n : ℕ => (p₂.2.down.1 / p₁.2.down.1) ^ n := by
          ext n
          change weightedBasisNorm 𝕜 b (wOf p₁) (b (e t n)) /
            weightedBasisNorm 𝕜 b (wOf p₂) (b (e t n)) = _
          rw [weightedBasisNorm_basis_of_pos b (hwOf_pos p₁) (e t n),
            weightedBasisNorm_basis_of_pos b (hwOf_pos p₂) (e t n), hwOf_e, hwOf_e]
          simp only [ht1', ht2', ↓reduceIte, inv_div_inv, div_pow]
        rw [hratio]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
  have hΦ_inj : Function.Injective Φ := fun p₁ p₂ hfeq => by
    by_contra hpne; have hind := hΦ_ind hpne; rw [hfeq] at hind
    exact (orderlyIndependent_iff.mp hind).1 (self_mem_testingSet _)
  let 𝒜 : Set (NormOrZero 𝕜 X) := Set.range Φ
  have h𝒜_ind : SetOrderlyIndependent 𝕜 𝒜 := setOrderlyIndependent_iff.mpr
    ⟨by rintro _ ⟨p, rfl⟩; rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace,
        Set.mem_singleton_iff]; exact hΦ_ne0 p,
     by rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne; exact hΦ_ind fun h => hne (congrArg Φ h)⟩
  have hParam_card : #Param = 2 ^ Module.rank 𝕜 X * 𝔠 := by
    have hrank : #B = Module.rank 𝕜 X :=
      hB_card.trans (Module.Free.rank_eq_card_chooseBasisIndex (R := 𝕜) (M := X)).symm
    simp [Param, Cardinal.mk_prod, mk_proper_nonempty_subsets, Cardinal.mk_Ioi_real, hrank]
  have h𝒜_card : #𝒜 = 2 ^ Module.rank 𝕜 X * 𝔠 := by
    dsimp only [𝒜]
    exact (Cardinal.lift_injective (Cardinal.mk_range_eq_of_injective hΦ_inj)).trans hParam_card
  refine ⟨⟨𝒜, h𝒜_ind, h𝒜_card⟩, ?_⟩
  have h𝒜_inf : Infinite 𝒜 := infinite_of_card_eq_two_pow_rank_mul_continuum h𝒜_card
  rcases (inferInstance : Nonempty 𝒜) with ⟨f₀, hf₀⟩
  let ψ : ↥(𝒜 \ {f₀}) → {p : NormOrZero 𝕜 X × NormOrZero 𝕜 X |
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ OrderlyIndependent 𝕜 p.1 p.2} := fun g =>
    ⟨(f₀, g.1),
      by have h := (setOrderlyIndependent_iff.mp h𝒜_ind).1 hf₀
         rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at h; exact h,
      by have h := (setOrderlyIndependent_iff.mp h𝒜_ind).1 g.2.1
         rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at h; exact h,
      (setOrderlyIndependent_iff.mp h𝒜_ind).2 hf₀ g.2.1 (Ne.symm g.2.2)⟩
  have hdiff_card : #(𝒜 \ {f₀} : Set (NormOrZero 𝕜 X)) = #𝒜 := by
    have hins : insert f₀ (𝒜 \ {f₀}) = 𝒜 := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hf₀]
    have hsum : #(𝒜 \ {f₀} : Set (NormOrZero 𝕜 X)) + 1 = #𝒜 := by
      conv_rhs => rw [← hins]
      rw [Cardinal.mk_insert (s := 𝒜 \ {f₀}) (a := f₀) fun h => h.2 rfl]
    have hdiff_inf : ℵ₀ ≤ #(𝒜 \ {f₀} : Set (NormOrZero 𝕜 X)) := by
      by_contra hlt; rw [not_le] at hlt
      have hsum_lt := Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0
      rw [hsum] at hsum_lt; exact not_lt_of_ge (Cardinal.aleph0_le_mk 𝒜) hsum_lt
    rw [← hsum]; exact (Cardinal.add_one_of_aleph0_le hdiff_inf).symm
  calc
    2 ^ Module.rank 𝕜 X * 𝔠 = #𝒜 := h𝒜_card.symm
    _ = #(𝒜 \ {f₀} : Set (NormOrZero 𝕜 X)) := hdiff_card.symm
    _ ≤ #{p : NormOrZero 𝕜 X × NormOrZero 𝕜 X |
          p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ OrderlyIndependent 𝕜 p.1 p.2} :=
        Cardinal.mk_le_of_injective (f := ψ) fun _ _ h => Subtype.ext (congrArg (fun x => x.1.2) h)

/-- Corollary 1 (Section 6, L892): on an infinite-dimensional linear space `𝒳`, if the feasible
set `Q(𝒩(𝒳))` generates `𝒩(𝒳) \ {O}`, then `𝒩(𝒳) \ {O}` has a basis and its non-primitive
dimension is at least `2 ^ Module.rank 𝕜 X * 𝔠`. -/
theorem evsNonPrimitiveDim_normOrZero_ge_of_isGenerator_feasibleSet.{u} (𝕜 : Type*) (X : Type u)
    [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (hgen : IsGenerator 𝕜 (feasibleSet 𝕜 (NormOrZero 𝕜 X))) :
    (∃ B : Set (NormOrZero 𝕜 X), IsEVSBasis 𝕜 B) ∧
      2 ^ Module.rank 𝕜 X * 𝔠 ≤ evsNonPrimitiveDim 𝕜 (NormOrZero 𝕜 X) := by
  have hemp : feasibleSet 𝕜 (NormOrZero 𝕜 X) = ∅ :=
    feasibleSet_normOrZero_eq_empty_of_not_finiteDimensional hinf
  rcases (norms_from_decomposition_orderlyIndependent 𝕜 X hinf).1 with ⟨𝒜, h𝒜_ind, h𝒜_card⟩
  have h𝒜_inf : Infinite 𝒜 := infinite_of_card_eq_two_pow_rank_mul_continuum h𝒜_card
  rcases (inferInstance : Nonempty 𝒜) with ⟨f₀, hf₀⟩
  have hf₀_np : f₀ ∈ nonPrimitiveSet (NormOrZero 𝕜 X) :=
    (setOrderlyIndependent_iff.mp h𝒜_ind).1 hf₀
  have hgen_eq := (isGenerator_iff.mp hgen).2
  rw [hemp, Set.biUnion_empty] at hgen_eq
  rw [hgen_eq] at hf₀_np
  exact False.elim hf₀_np

/-- Corollary 2 (Section 6, L900): on any infinite-dimensional linear space `𝒳` over `𝕜`, there
exists a family `𝒜 : Set (NormOrZero 𝕜 X)` of nonzero norms of cardinality
`2 ^ Module.rank 𝕜 X * 𝔠` whose elements are pairwise `TotallyNonEquivalent`. -/
theorem exists_pairwise_totallyNonEquivalent_norms (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    ∃ 𝒜 : Set (NormOrZero 𝕜 X),
      (∀ f ∈ 𝒜, f ≠ 0) ∧
      #𝒜 = 2 ^ Module.rank 𝕜 X * 𝔠 ∧
      𝒜.Pairwise TotallyNonEquivalent := by
  rcases (norms_from_decomposition_orderlyIndependent 𝕜 X hinf).1 with ⟨𝒜, h𝒜_ind, h𝒜_card⟩
  rcases setOrderlyIndependent_iff.mp h𝒜_ind with ⟨h𝒜_sub, h𝒜_pair⟩
  have h𝒜_ne0 : ∀ f ∈ 𝒜, f ≠ 0 := fun f hf => by
    have hmem := h𝒜_sub hf
    rw [mem_nonPrimitiveSet, normOrZero_primitiveSpace, Set.mem_singleton_iff] at hmem
    exact hmem
  refine ⟨𝒜, h𝒜_ne0, h𝒜_card, fun f hf g hg hfg => ?_⟩
  exact (orderlyIndependent_iff_totallyNonEquivalent (h𝒜_ne0 f hf) (h𝒜_ne0 g hg)).mp
    (h𝒜_pair hf hg hfg)

end InfiniteDimensionalNorms

end Papers.arxiv_2411_15141
end
