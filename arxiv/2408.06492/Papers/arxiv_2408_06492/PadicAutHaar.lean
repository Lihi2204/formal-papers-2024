module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2408_06492.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# $p$-adic Matrix Cokernels, Nonsingular Haar Locus, and $\mathrm{GL}_k(\mathbb{Z}/p^l\mathbb{Z})$

Matrix cokernel Pontryagin transpose duality, non-singular Haar full-measure locus, and finite
general linear group cardinalities modulo $p^l$ from Sections 2.3 and 2.5 of Nikita Lvov, *A Random
Walk on the Category of Finite Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard
Lean axioms:

1. **$p$-adic matrix cokernels, non-singular Haar locus, and transpose Pontryagin duality**:
   cokernel module `matrixCoker M`, equivalence `Finite (matrixCoker M) ↔ M.det ≠ 0`, additive
   $p$-group property, vanishing Haar measure `haarProb _ {M | M.det = 0} = 0`, and Pontryagin
   duality `matrixCoker A.transpose ≃+ (matrixCoker A →+ QpModZp p)`.
2. **Cardinality of $\mathrm{GL}_k(\mathbb{Z}/p^l\mathbb{Z})$**: exact formula
   $p^{(l-1)k^2} \prod_{i=0}^{k-1} (p^k - p^i)$ and normalization ratio $c_0 / c_k$.

## Main declarations

* **Matrix cokernels and transpose duality**:
  `Papers.arxiv_2408_06492.matrixCoker`,
  `Papers.arxiv_2408_06492.injective_mulVecLin_of_det_ne_zero`,
  `Papers.arxiv_2408_06492.isAddPGroup_matrixCoker_of_det_ne_zero`,
  `Papers.arxiv_2408_06492.finite_matrixCoker_iff_det_ne_zero`,
  `Papers.arxiv_2408_06492.haarProb_matrix_det_eq_zero`,
  `Papers.arxiv_2408_06492.matrixCokerTransposeEquivCharDual`,
  `Papers.arxiv_2408_06492.nonempty_matrixCoker_transpose_addEquiv`,
  `Papers.arxiv_2408_06492.natCard_matrixCoker_transpose`.
* **Finite general linear groups modulo $p^l$**:
  `Papers.arxiv_2408_06492.natCard_GL_zmod_pow`,
  `Papers.arxiv_2408_06492.card_GL_zmod_pow_div`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Section 2.5 (L2816) — `matrixCokerTransposeEquivCharDual` and `natCard_matrixCoker_transpose`.
* Section 2.5 (L2751, L2985, L3076–3081) — `natCard_GL_zmod_pow` and `card_GL_zmod_pow_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-- Scoped compactness instance on finite matrices over a compact space. -/
scoped instance instCompactSpaceMatrix {m n R : Type*} [TopologicalSpace R] [CompactSpace R] :
    CompactSpace (Matrix m n R) :=
  inferInstanceAs <| CompactSpace (m → n → R)

/-- Scoped second-countability instance on countable matrices over a second-countable space. -/
scoped instance instSecondCountableTopologyMatrix {m n R : Type*} [Countable m] [Countable n]
    [TopologicalSpace R] [SecondCountableTopology R] : SecondCountableTopology (Matrix m n R) :=
  inferInstanceAs <| SecondCountableTopology (m → n → R)

/-! ### 1. $p$-adic Matrix Cokernels, Non-Singular Haar Locus, and Transpose Duality -/

section MatrixCoker

/-- Cokernel $R^m / M(R^n)$ of an $m \times n$ matrix $M$ over a commutative ring $R$. -/
abbrev matrixCoker {m n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin n) R) : Type _ :=
  (Fin m → R) ⧸ LinearMap.range M.mulVecLin

lemma matrixCoker_def {m n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin n) R) :
    matrixCoker M = ((Fin m → R) ⧸ LinearMap.range M.mulVecLin) := by rfl

/-- If $M \in M_n(\mathbb{Z}_p)$ has nonzero determinant, left multiplication by $M$ on
$\mathbb{Z}_p^n$ is injective. -/
theorem injective_mulVecLin_of_det_ne_zero {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) :
    Injective M.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hadj : M.det • x = 0 := by
    calc
      M.det • x = (M.det • (1 : Matrix (Fin n) (Fin n) ℤ_[p])).mulVec x := by
        rw [smul_mulVec, one_mulVec]
      _ = (M.adjugate * M).mulVec x := by rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVecLin x) := (mulVec_mulVec x M.adjugate M).symm
      _ = 0 := by rw [LinearMap.mem_ker.mp hx, mulVec_zero]
  exact (smul_eq_zero.mp hadj).resolve_left hM

private lemma det_smul_mem_range_mulVecLin {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R) :
    M.det • y ∈ LinearMap.range M.mulVecLin := by
  refine ⟨M.adjugate.mulVec y, ?_⟩
  change M.mulVec (M.adjugate.mulVec y) = M.det • y
  rw [mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec]

private noncomputable def quotDetPiToMatrixCoker {p n : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℤ_[p]) :
    (Fin n → (ℤ_[p] ⧸ Ideal.span {M.det})) →ₗ[ℤ_[p]] matrixCoker M :=
  ∑ i : Fin n,
    (Submodule.liftQ (Ideal.span {M.det})
      ((LinearMap.range M.mulVecLin).mkQ.comp (LinearMap.single ℤ_[p] (fun _ : Fin n ↦ ℤ_[p]) i))
      fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        have hsing : (LinearMap.single ℤ_[p] (fun _ : Fin n ↦ ℤ_[p]) i) (M.det * c) =
            M.det • Pi.single i c := by
          ext j; simp [Pi.single_apply, mul_ite]
        rw [hsing]
        exact det_smul_mem_range_mulVecLin M (Pi.single i c)).comp
      (LinearMap.proj i)

private lemma surjective_quotDetPiToMatrixCoker {p n : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) ℤ_[p]) :
    Surjective (quotDetPiToMatrixCoker M) := by
  intro q
  refine Submodule.Quotient.induction_on _ q fun y ↦ ⟨fun i ↦ Submodule.Quotient.mk (y i), ?_⟩
  simp only [quotDetPiToMatrixCoker, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Submodule.liftQ_apply, LinearMap.single_apply]
  rw [← map_sum, Finset.univ_sum_single y, Submodule.mkQ_apply]

/-- If $M \in M_n(\mathbb{Z}_p)$ has nonzero determinant, its cokernel is an additive $p$-group. -/
theorem isAddPGroup_matrixCoker_of_det_ne_zero {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) :
    IsAddPGroup p (matrixCoker M) := by
  have : Finite (ℤ_[p] ⧸ Ideal.span {M.det}) := PadicInt.finite_quotient_span hM
  have hcard : Nat.card (Fin n → (ℤ_[p] ⧸ Ideal.span {M.det})) = p ^ (n * M.det.valuation) := by
    rw [Nat.card_pi, Finset.prod_const, Finset.card_fin, PadicInt.natCard_quotient_span hM,
      ← pow_mul, mul_comm]
  have hP : IsAddPGroup p (Fin n → (ℤ_[p] ⧸ Ideal.span {M.det})) := IsAddPGroup.of_card hcard
  intro x
  obtain ⟨g, rfl⟩ := surjective_quotDetPiToMatrixCoker M x
  obtain ⟨k, hk⟩ := hP g
  exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- For $M \in M_n(\mathbb{Z}_p)$, `matrixCoker M` is finite iff $\det M \neq 0$. -/
theorem finite_matrixCoker_iff_det_ne_zero {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} :
    Finite (matrixCoker M) ↔ M.det ≠ 0 := by
  refine ⟨fun hfin hdet ↦ ?_, fun hM ↦ ?_⟩
  · let MQ : Matrix (Fin n) (Fin n) ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix M
    have hdetQ : LinearMap.det (Matrix.toLin' MQ) = 0 := by
      rw [LinearMap.det_toLin', ← RingHom.map_det, hdet, map_zero]
    have hlt : LinearMap.range (Matrix.toLin' MQ) < ⊤ :=
      LinearMap.range_lt_top_of_det_eq_zero hdetQ
    have hex : ∃ i₀ : Fin n, Pi.single i₀ (1 : ℚ_[p]) ∉ LinearMap.range (Matrix.toLin' MQ) := by
      by_contra! hall
      refine hlt.ne (top_unique fun v _ ↦ ?_)
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun i _ ↦ ?_
      have hi : Pi.single i (v i) = v i • Pi.single i (1 : ℚ_[p]) := by
        ext j; simp [Pi.single_apply]
      rw [hi]
      exact Submodule.smul_mem _ (v i) (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    let y : Fin n → ℤ_[p] := Pi.single i₀ 1
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun m : ℕ ↦ m • ((LinearMap.range M.mulVecLin).mkQ y))
    wlog hlt_ab : a < b generalizing a b
    · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) hab.symm)
    have hmem : (b - a) • y ∈ LinearMap.range M.mulVecLin := by
      rw [← Submodule.ker_mkQ (LinearMap.range M.mulVecLin), LinearMap.mem_ker]
      apply add_right_cancel (b := a • (LinearMap.range M.mulVecLin).mkQ y)
      rw [zero_add, ← map_nsmul (LinearMap.range M.mulVecLin).mkQ a, ← map_add, ← add_smul,
        Nat.sub_add_cancel hlt_ab.le, map_nsmul, ← heq, map_nsmul]
    obtain ⟨x, hx⟩ := hmem
    have hm0 : ((b - a : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt_ab)
    refine hi₀ ⟨((b - a : ℕ) : ℚ_[p])⁻¹ • fun j ↦ (x j : ℚ_[p]), ?_⟩
    ext j
    have hxj := congr_arg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) (congr_fun hx j)
    have hmul : ∑ k, (M j k : ℚ_[p]) * (x k : ℚ_[p]) =
        ((b - a : ℕ) : ℚ_[p]) * (Pi.single i₀ (1 : ℚ_[p]) : Fin n → ℚ_[p]) j := by
      by_cases hji : j = i₀ <;>
        simpa [Matrix.mulVec, dotProduct, y, Pi.single_apply, hji] using hxj
    change ∑ k, (M j k : ℚ_[p]) * (((b - a : ℕ) : ℚ_[p])⁻¹ * (x k : ℚ_[p])) =
      (Pi.single i₀ (1 : ℚ_[p]) : Fin n → ℚ_[p]) j
    calc
      ∑ k, (M j k : ℚ_[p]) * (((b - a : ℕ) : ℚ_[p])⁻¹ * (x k : ℚ_[p])) =
          ((b - a : ℕ) : ℚ_[p])⁻¹ * ∑ k, (M j k : ℚ_[p]) * (x k : ℚ_[p]) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (Pi.single i₀ (1 : ℚ_[p]) : Fin n → ℚ_[p]) j := by
        rw [hmul, inv_mul_cancel_left₀ hm0]
  · have : Finite (ℤ_[p] ⧸ Ideal.span {M.det}) := PadicInt.finite_quotient_span hM
    exact Finite.of_surjective _ (surjective_quotDetPiToMatrixCoker M)

private lemma haarProb_padicInt_singleton {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    haarProb ℤ_[p] ({a} : Set ℤ_[p]) = 0 := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (p : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp1
  have hlim : Tendsto (fun l : ℕ ↦ ((p : ℝ≥0∞)⁻¹) ^ l) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim fun l ↦ ?_)
  let U : AddSubgroup ℤ_[p] := (PadicInt.toZModPow (p := p) l).toAddMonoidHom.ker
  have hU_open : IsOpen (U : Set ℤ_[p]) :=
    (PadicInt.continuous_toZModPow l).isOpen_preimage {0} (isOpen_discrete _)
  have hsurj : Surjective (PadicInt.toZModPow (p := p) l).toAddMonoidHom := fun z ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(k : ℤ_[p]), map_intCast (PadicInt.toZModPow l) k⟩
  have hind : U.index = p ^ l := by
    rw [AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
      Nat.card_zmod]
  have hsub : ({a} : Set ℤ_[p]) ⊆ (a + ·) '' (U : Set ℤ_[p]) := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact ⟨0, U.zero_mem, add_zero a⟩
  calc
    haarProb ℤ_[p] ({a} : Set ℤ_[p]) ≤ haarProb ℤ_[p] ((a + ·) '' (U : Set ℤ_[p])) :=
      measure_mono hsub
    _ = (U.index : ℝ≥0∞)⁻¹ := haarProb_coset_of_isOpen hU_open a
    _ = ((p : ℝ≥0∞)⁻¹) ^ l := by rw [hind, Nat.cast_pow, ENNReal.inv_pow]

/-- Singular $n \times n$ matrices over $\mathbb{Z}_p$ have Haar probability measure zero. -/
theorem haarProb_matrix_det_eq_zero (p n : ℕ) [Fact p.Prime] :
    haarProb (Matrix (Fin n) (Fin n) ℤ_[p]) {M | M.det = 0} = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Rest := Matrix (Fin n) (Fin n) ℤ_[p] × ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))
    let e : (Rest × ℤ_[p]) ≃+ Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ_[p] :=
      { toFun := fun x ↦ Matrix.of fun i j ↦
          Fin.cases (Fin.cases x.2 x.1.2.2 j) (fun i' ↦ Fin.cases (x.1.2.1 i') (x.1.1 i') j) i
        invFun := fun M ↦ ((Matrix.of fun i j ↦ M i.succ j.succ,
          (fun i ↦ M i.succ 0, fun j ↦ M 0 j.succ)), M 0 0)
        left_inv := fun ⟨⟨B, c, r⟩, a⟩ ↦ by ext <;> simp
        right_inv := fun M ↦ by
          ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases rfl (fun _ ↦ rfl) j
        map_add' := fun x y ↦ by
          ext i j; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases rfl (fun _ ↦ rfl) j }
    have he_cont : Continuous e := continuous_matrixOf.mpr <| continuous_pi fun i ↦
      Fin.cases (continuous_pi fun j ↦ Fin.cases continuous_snd
        (fun k ↦ (continuous_apply k).comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))) j)
        (fun i' ↦ continuous_pi fun j ↦ Fin.cases
          ((continuous_apply i').comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
          (fun j' ↦ (continuous_apply_apply i' j').comp (continuous_fst.comp continuous_fst)) j) i
    let S : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ_[p]) := {M | M.det = 0}
    have hS_closed : IsClosed S := isClosed_eq continuous_id.matrix_det continuous_const
    rw [← haarProb_map_addEquiv e he_cont,
      Measure.map_apply he_cont.measurable hS_closed.measurableSet, ← haarProb_prod,
      Measure.measure_prod_null (hS_closed.preimage he_cont).measurableSet,
      Filter.EventuallyEq, ae_iff]
    have hnull : haarProb Rest {u : Rest | u.1.det = 0} = 0 := by
      rw [← haarProb_prod]
      have hset : {u : Rest | u.1.det = 0} = {B | B.det = 0} ×ˢ univ :=
        Set.ext fun ⟨B, v⟩ ↦ ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
      rw [hset, Measure.prod_prod, ih, zero_mul]
    refine measure_mono_null (fun u hu ↦ ?_) hnull
    by_contra hB
    apply hu
    have hsub : (Prod.mk u ⁻¹' (e ⁻¹' S)).Subsingleton := fun a₁ ha₁ a₂ ha₂ ↦ by
      have hexp : ∀ a : ℤ_[p], (e (u, a)).det = a * u.1.det +
          ∑ k : Fin n, (-1) ^ (k.succ : ℕ) * u.2.2 k *
            ((e (u, 0)).submatrix Fin.succ k.succ.succAbove).det := fun a ↦ by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hsub0 : (e (u, a)).submatrix Fin.succ (Fin.succAbove 0) = u.1 := by
          ext i j; simp [e]
        have he00 : (e (u, a)) 0 0 = a := rfl
        rw [Fin.val_zero, pow_zero, one_mul, he00, hsub0]
        rfl
      have hdiff : (a₁ - a₂) * u.1.det = 0 := by
        have h1 : (e (u, a₁)).det = 0 := ha₁
        have h2 : (e (u, a₂)).det = 0 := ha₂
        rw [hexp a₁] at h1; rw [hexp a₂] at h2
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hB)
    rcases hsub.eq_empty_or_singleton with hemp | ⟨a, ha⟩
    · simp [hemp]
    · simp [ha, haarProb_padicInt_singleton]

private noncomputable def castPadicVecLin (p n : ℕ) [Fact p.Prime] :
    (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℚ_[p]) where
  toFun y i := (y i : ℚ_[p])
  map_add' y₁ y₂ := by ext i; simp
  map_smul' c y := by ext i; simp [Algebra.smul_def]

private lemma isUnit_det_mapMatrix_padic {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    IsUnit ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A).det := by
  refine IsUnit.mk0 _ fun h ↦ hA (PadicInt.coe_inj.mp ?_)
  rw [← RingHom.map_det] at h
  simpa using h

private noncomputable def transposeToCharDualPreLin {p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin n) (Fin n) ℤ_[p]) (v : Fin n → ℤ_[p]) :
    (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] QpModZp p where
  toFun y :=
    (1 : Submodule ℤ_[p] ℚ_[p]).mkQ
      (dotProduct (castPadicVecLin p n v)
        (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A)⁻¹.mulVec (castPadicVecLin p n y)))
  map_add' y₁ y₂ := by rw [map_add, mulVec_add, dotProduct_add, map_add]
  map_smul' c y := by
    let ι := castPadicVecLin p n
    let AQ := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A
    change (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (dotProduct (ι v) (AQ⁻¹.mulVec (ι (c • y)))) =
      c • (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (dotProduct (ι v) (AQ⁻¹.mulVec (ι y)))
    rw [← map_smul, map_smul ι]
    have hsmul : dotProduct (ι v) (AQ⁻¹.mulVec (c • ι y)) =
        c • dotProduct (ι v) (AQ⁻¹.mulVec (ι y)) := by
      have hc : c • ι y = (c : ℚ_[p]) • ι y := by ext i; simp [Algebra.smul_def]
      rw [hc, mulVec_smul, dotProduct_smul, smul_eq_mul, Algebra.smul_def]
      rfl
    rw [hsmul]

private noncomputable def transposeToCharDualHom {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    (Fin n → ℤ_[p]) →+ (matrixCoker A →+ QpModZp p) where
  toFun v :=
    (Submodule.liftQ (LinearMap.range A.mulVecLin) (transposeToCharDualPreLin A v)
      fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        let ι := castPadicVecLin p n
        let AQ := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A
        rw [LinearMap.mem_ker]
        change (1 : Submodule ℤ_[p] ℚ_[p]).mkQ
          (dotProduct (ι v) (AQ⁻¹.mulVec (ι (A.mulVecLin x)))) = 0
        have hxQ : ι (A.mulVecLin x) = AQ.mulVec (ι x) := by
          ext i; simp [ι, castPadicVecLin, AQ, Matrix.mulVec, dotProduct]
        rw [hxQ, mulVec_mulVec, Matrix.nonsing_inv_mul AQ (isUnit_det_mapMatrix_padic hA),
          one_mulVec, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
        exact ⟨∑ i, v i * x i, by simp [ι, castPadicVecLin, dotProduct]⟩).toAddMonoidHom
  map_zero' := AddMonoidHom.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun y ↦ by
      simp [transposeToCharDualPreLin]
  map_add' v₁ v₂ := AddMonoidHom.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun y ↦ by
      simp [transposeToCharDualPreLin, add_dotProduct]

private lemma transposeToCharDualHom_apply_mk {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) (v y : Fin n → ℤ_[p]) :
    transposeToCharDualHom hA v (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (dotProduct (castPadicVecLin p n v)
        (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix A)⁻¹.mulVec (castPadicVecLin p n y))) := by
  simp [transposeToCharDualHom, transposeToCharDualPreLin]

private lemma ker_transposeToCharDualHom {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    (transposeToCharDualHom hA).ker = (LinearMap.range A.transpose.mulVecLin).toAddSubgroup := by
  let AQ : Matrix (Fin n) (Fin n) ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A
  have hAQ_det : IsUnit AQ.det := isUnit_det_mapMatrix_padic hA
  let ι := castPadicVecLin p n
  ext v
  rw [AddMonoidHom.mem_ker]
  refine ⟨fun hv ↦ ?_, fun ⟨z, hz⟩ ↦ AddMonoidHom.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun y ↦ ?_⟩
  · have hcoord : ∀ j : Fin n, (AQ⁻¹.transpose.mulVec (ι v)) j ∈ (1 : Submodule ℤ_[p] ℚ_[p]) := by
      intro j
      have hj := DFunLike.congr_fun hv (Submodule.Quotient.mk (Pi.single j 1))
      rw [transposeToCharDualHom_apply_mk] at hj
      change Submodule.Quotient.mk (dotProduct (ι v) (AQ⁻¹.mulVec (ι (Pi.single j 1)))) =
        (0 : QpModZp p) at hj
      rw [Submodule.Quotient.mk_eq_zero] at hj
      have hdot : dotProduct (ι v) (AQ⁻¹.mulVec (ι (Pi.single j 1))) =
          (AQ⁻¹.transpose.mulVec (ι v)) j := by
        have hps : ι (Pi.single j 1) = Pi.single j 1 := by
          ext i; by_cases hij : i = j <;> simp [ι, castPadicVecLin, hij]
        rw [hps, dotProduct_mulVec, mulVec_transpose, dotProduct_single, mul_one]
      rwa [← hdot]
    choose z hz using fun j ↦ Submodule.mem_one.mp (hcoord j)
    refine ⟨z, ?_⟩
    ext i
    have hmul : (AQ.transpose.mulVec (ι z)) i = (ι v) i := by
      have hzQ : ι z = AQ⁻¹.transpose.mulVec (ι v) := funext hz
      rw [hzQ, mulVec_mulVec, ← transpose_mul, Matrix.nonsing_inv_mul AQ hAQ_det, transpose_one,
        one_mulVec]
    simpa [AQ, ι, castPadicVecLin, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hmul
  · subst hz
    rw [transposeToCharDualHom_apply_mk]
    change Submodule.Quotient.mk (dotProduct (ι (A.transpose.mulVecLin z)) (AQ⁻¹.mulVec (ι y))) = 0
    have hzQ : ι (A.transpose.mulVecLin z) = AQ.transpose.mulVec (ι z) := by
      ext i
      simp only [AQ, ι, castPadicVecLin, LinearMap.coe_mk, AddHom.coe_mk, mulVecLin_apply,
        mulVec_transpose, vecMul, dotProduct, Matrix.mulVec, RingHom.mapMatrix_apply,
        transpose_apply, PadicInt.coe_sum, PadicInt.coe_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hzQ, mulVec_transpose, dotProduct_mulVec, vecMul_vecMul,
      Matrix.mul_nonsing_inv AQ hAQ_det, vecMul_one, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_one]
    exact ⟨∑ i, z i * y i, by simp [ι, castPadicVecLin, dotProduct]⟩

private lemma surjective_transposeToCharDualHom {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    Surjective (transposeToCharDualHom hA) := by
  let AQ : Matrix (Fin n) (Fin n) ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A
  have hAQ_det : IsUnit AQ.det := isUnit_det_mapMatrix_padic hA
  let ι := castPadicVecLin p n
  have hP : IsAddPGroup p (matrixCoker A) := isAddPGroup_matrixCoker_of_det_ne_zero hA
  intro χ
  choose q hq using fun j : Fin n ↦
    Submodule.Quotient.mk_surjective _ (χ (Submodule.Quotient.mk (Pi.single j 1)))
  have hcol : ∀ k : Fin n, (AQ.transpose.mulVec q) k ∈ (1 : Submodule ℤ_[p] ℚ_[p]) := by
    intro k
    have hk0 : (LinearMap.range A.mulVecLin).mkQ (A.mulVec (Pi.single k 1)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨Pi.single k 1, rfl⟩
    have hsum : A.mulVec (Pi.single k 1) = ∑ j : Fin n, A j k • Pi.single j (1 : ℤ_[p]) := by
      ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hχ0 : χ ((LinearMap.range A.mulVecLin).mkQ (A.mulVec (Pi.single k 1))) = 0 := by
      rw [hk0, map_zero]
    rw [hsum, map_sum, map_sum] at hχ0
    have hsmul : (∑ j : Fin n, χ ((LinearMap.range A.mulVecLin).mkQ (A j k • Pi.single j 1))) =
        (1 : Submodule ℤ_[p] ℚ_[p]).mkQ ((AQ.transpose.mulVec q) k) := by
      rw [show (AQ.transpose.mulVec q) k = ∑ j : Fin n, (A j k : ℚ_[p]) * q j by
        simp [AQ, Matrix.mulVec, dotProduct], map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, addMonoidHom_map_padicInt_smul hP χ, Submodule.mkQ_apply, ← hq j]
      change A j k • (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (q j) = _
      rw [← map_smul, Algebra.smul_def]
      rfl
    rw [hsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hχ0
    exact hχ0
  choose v hv using fun k ↦ Submodule.mem_one.mp (hcol k)
  refine ⟨v, AddMonoidHom.ext fun z ↦ Submodule.Quotient.induction_on _ z fun y ↦ ?_⟩
  have hvQ : AQ⁻¹.transpose.mulVec (ι v) = q := by
    have hv' : ι v = AQ.transpose.mulVec q := funext hv
    rw [hv', mulVec_mulVec, ← transpose_mul, Matrix.mul_nonsing_inv AQ hAQ_det,
      transpose_one, one_mulVec]
  have hy_sum : y = ∑ j : Fin n, y j • Pi.single j 1 := by
    ext j; simp [Pi.single_apply]
  change transposeToCharDualHom hA v ((LinearMap.range A.mulVecLin).mkQ y) =
    χ ((LinearMap.range A.mulVecLin).mkQ y)
  conv_rhs => rw [hy_sum, map_sum, map_sum]
  have hrhs : (∑ j : Fin n, χ ((LinearMap.range A.mulVecLin).mkQ (y j • Pi.single j 1))) =
      (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (dotProduct q (ι y)) := by
    rw [dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, addMonoidHom_map_padicInt_smul hP χ, Submodule.mkQ_apply, ← hq j]
    change y j • (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (q j) =
      (1 : Submodule ℤ_[p] ℚ_[p]).mkQ (q j * (y j : ℚ_[p]))
    rw [← map_smul, Algebra.smul_def, mul_comm]
    rfl
  rw [hrhs, Submodule.mkQ_apply, Submodule.mkQ_apply, transposeToCharDualHom_apply_mk]
  change Submodule.Quotient.mk (dotProduct (ι v) (AQ⁻¹.mulVec (ι y))) = Submodule.Quotient.mk _
  rw [dotProduct_mulVec, ← mulVec_transpose, hvQ]

/-- Pontryagin transpose-cokernel isomorphism
$\mathrm{coker}(A^T) \simeq \mathrm{Hom}(\mathrm{coker}(A), \mathbb{Q}_p / \mathbb{Z}_p)$ for
non-singular $A \in M_n(\mathbb{Z}_p)$. -/
noncomputable def matrixCokerTransposeEquivCharDual {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    matrixCoker A.transpose ≃+ (matrixCoker A →+ QpModZp p) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_transposeToCharDualHom hA).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (transposeToCharDualHom hA)
      (surjective_transposeToCharDualHom hA))

/-- Noncanonical additive isomorphism $\mathrm{coker}(A^T) \simeq \mathrm{coker}(A)$ for
non-singular $A \in M_n(\mathbb{Z}_p)$. -/
theorem nonempty_matrixCoker_transpose_addEquiv {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    Nonempty (matrixCoker A.transpose ≃+ matrixCoker A) := by
  have : Finite (matrixCoker A) := finite_matrixCoker_iff_det_ne_zero.mpr hA
  obtain ⟨e⟩ :=
    nonempty_charDual_addEquiv (matrixCoker A) (isAddPGroup_matrixCoker_of_det_ne_zero hA)
  exact ⟨(matrixCokerTransposeEquivCharDual hA).trans e⟩

/-- Equality of cokernel cardinalities $|\mathrm{coker}(A^T)| = |\mathrm{coker}(A)|$ for
non-singular $A \in M_n(\mathbb{Z}_p)$. -/
theorem natCard_matrixCoker_transpose {p n : ℕ} [Fact p.Prime]
    {A : Matrix (Fin n) (Fin n) ℤ_[p]} (hA : A.det ≠ 0) :
    Nat.card (matrixCoker A.transpose) = Nat.card (matrixCoker A) := by
  obtain ⟨e⟩ := nonempty_matrixCoker_transpose_addEquiv hA
  exact Nat.card_congr e.toEquiv

end MatrixCoker

/-! ### 2. Cardinality of $\mathrm{GL}_k(\mathbb{Z}/p^l\mathbb{Z})$ -/

section CardGLZModPow

private lemma isUnit_zmod_pow_iff_castHom {p l : ℕ} [Fact p.Prime] (hl : 1 ≤ l)
    (d : ZMod (p ^ l)) :
    IsUnit d ↔ IsUnit (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) d) := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l (Fact.out : p.Prime).ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val d, ZMod.isUnit_iff_coprime]
  rw [Nat.coprime_pow_right_iff (by omega : 0 < l), ← ZMod.isUnit_iff_coprime]
  conv_rhs => rw [← ZMod.natCast_zmod_val d, map_natCast]

/-- Exact cardinality of $\mathrm{GL}_k(\mathbb{Z}/p^l\mathbb{Z})$ for $l \ge 1$. -/
theorem natCard_GL_zmod_pow {p k l : ℕ} [Fact p.Prime] (hl : 1 ≤ l) :
    Nat.card (Matrix.GeneralLinearGroup (Fin k) (ZMod (p ^ l))) =
      p ^ ((l - 1) * k ^ 2) * ∏ i : Fin k, (p ^ k - p ^ (i : ℕ)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  let π : ZMod (p ^ l) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  let Φ := Matrix.GeneralLinearGroup.map (n := Fin k) π
  have hΦ_surj : Surjective Φ := fun g ↦ by
    let M : Matrix (Fin k) (Fin k) (ZMod (p ^ l)) := fun i j ↦ ((g.1 i j).val : ZMod (p ^ l))
    have hmap : π.mapMatrix M = g.1 := by
      ext i j
      change π ((g.1 i j).val : ZMod (p ^ l)) = g.1 i j
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hdet : IsUnit M.det := (isUnit_zmod_pow_iff_castHom hl M.det).mpr (by
      rw [RingHom.map_det, hmap]
      exact (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)
    refine ⟨Matrix.nonsingInvUnit M hdet, Units.ext ?_⟩
    exact hmap
  have hπ_surj : Surjective π.toAddMonoidHom := fun z ↦
    ⟨(z.val : ZMod (p ^ l)), by change π (z.val : ZMod (p ^ l)) = z; simp⟩
  have hcard_ker_π : Nat.card π.toAddMonoidHom.ker = p ^ (l - 1) := by
    have hmul : Nat.card π.toAddMonoidHom.ker * p = p ^ l := by
      have hlag := AddSubgroup.card_mul_index π.toAddMonoidHom.ker
      rw [AddSubgroup.index,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hπ_surj).toEquiv,
        Nat.card_zmod, Nat.card_zmod] at hlag
      exact hlag
    have hpow : p ^ l = p ^ (l - 1) * p := by
      conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
    exact Nat.mul_right_cancel hp.pos (hmul.trans hpow)
  let eKer : Φ.ker ≃ (Fin k → Fin k → π.toAddMonoidHom.ker) :=
    { toFun := fun u i j ↦ ⟨u.1.1 i j - (1 : Matrix (Fin k) (Fin k) (ZMod (p ^ l))) i j, by
        have hu : ((Φ u.1).1 : Matrix (Fin k) (Fin k) (ZMod p)) i j =
            (1 : Matrix (Fin k) (Fin k) (ZMod p)) i j := by
          rw [show Φ u.1 = 1 from u.2]; rfl
        change π (u.1.1 i j - (1 : Matrix (Fin k) (Fin k) (ZMod (p ^ l))) i j) = 0
        rw [map_sub]
        simpa [Φ, Matrix.one_apply, apply_ite π] using sub_eq_zero.mpr hu⟩
      invFun := fun N ↦
        let M : Matrix (Fin k) (Fin k) (ZMod (p ^ l)) :=
          1 + Matrix.of fun i j ↦ (N i j : ZMod (p ^ l))
        have hmap : π.mapMatrix M = 1 := by
          ext i j
          have hN : π (N i j : ZMod (p ^ l)) = 0 := (N i j).2
          change π (M i j) = (1 : Matrix (Fin k) (Fin k) (ZMod p)) i j
          simp [M, hN, Matrix.one_apply, apply_ite π]
        have hdet : IsUnit M.det := (isUnit_zmod_pow_iff_castHom hl M.det).mpr (by
          rw [RingHom.map_det, hmap, det_one]
          exact isUnit_one)
        ⟨Matrix.nonsingInvUnit M hdet, Units.ext hmap⟩
      left_inv := fun u ↦ by
        ext i j; simp [Matrix.nonsingInvUnit]
      right_inv := fun N ↦ by
        ext i j; simp [Matrix.nonsingInvUnit] }
  have hcard_ker : Nat.card Φ.ker = p ^ ((l - 1) * k ^ 2) := by
    rw [Nat.card_congr eKer, Nat.card_pi, Finset.prod_const, Finset.card_fin]
    simp_rw [Nat.card_pi, Finset.prod_const, Finset.card_fin, hcard_ker_π, ← pow_mul, sq]
    ring_nf
  have hlag := Subgroup.card_mul_index Φ.ker
  rw [Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ_surj).toEquiv,
    hcard_ker, Matrix.card_GL_field, ZMod.card] at hlag
  exact hlag.symm

/-- Ratio $|\mathrm{GL}_k(\mathbb{Z}/p^l\mathbb{Z})| / p^{lk^2} = c_0 / c_k$ for $l \ge 1$. -/
theorem card_GL_zmod_pow_div {p k l : ℕ} [Fact p.Prime] (hl : 1 ≤ l) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin k) (ZMod (p ^ l))) : ℝ) /
      ((p : ℝ) ^ (l * k ^ 2)) = c0 p / ck p k := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [natCard_GL_zmod_pow hl, Nat.cast_mul, Nat.cast_pow,
    show l * k ^ 2 = (l - 1) * k ^ 2 + k ^ 2 by
      have : l = (l - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring,
    pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hp0), sq, pow_mul, Nat.cast_prod]
  have hprod : (∏ i : Fin k, ((p ^ k - p ^ (i : ℕ) : ℕ) : ℝ)) / ((p : ℝ) ^ k) ^ k =
      ∏ i : Fin k, (1 - ((p : ℝ) ^ (k - (i : ℕ)))⁻¹) := by
    rw [show ((p : ℝ) ^ k) ^ k = ∏ _i : Fin k, (p : ℝ) ^ k by
      rw [Finset.prod_const, Finset.card_fin], ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right hp.pos i.2.le), Nat.cast_pow, Nat.cast_pow, sub_div,
      div_self (pow_ne_zero k hp0)]
    congr 1
    have hk : (p : ℝ) ^ k = (p : ℝ) ^ (i : ℕ) * (p : ℝ) ^ (k - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le i.2.le]
    rw [hk, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]
  rw [hprod, Fin.prod_univ_eq_prod_range (fun m : ℕ ↦ 1 - ((p : ℝ) ^ (k - m))⁻¹) k,
    ← Finset.prod_range_reflect]
  have hrefl : (∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - (k - 1 - j)))⁻¹)) =
      ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (j + 1))⁻¹) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    rw [show k - (k - 1 - j) = j + 1 by omega]
  rw [hrefl, c0_eq_prod_mul_ck hp k, mul_div_cancel_right₀ _ (ck_pos hp k).ne']

end CardGLZModPow

end Papers.arxiv_2408_06492
