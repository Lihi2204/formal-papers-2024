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

public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.Extensions
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.PadicAutHaar
public import Papers.arxiv_2408_06492.RandomMatrices
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Random Matrix Realizations of Transition Kernels

Openness of $p$-adic cokernel fibers, partition Tonelli helper lemmas, and the exact random matrix
realizations of the transition kernels $d^{*k}$, $d^k$, $\Delta_0^{\mathbb{Z}_p^k}$, $d^*$, $d$,
and $\Delta_0$ from Sections 1.2 and 1.3 of Nikita Lvov, *A Random Walk on the Category of Finite
Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* **Reusable structural and measure-theoretic helpers**:
  `Papers.arxiv_2408_06492.isOpen_matrixCoker_addEquiv`,
  `Papers.arxiv_2408_06492.isOpen_augmentRows_linearEquiv_groupK`,
  `Papers.arxiv_2408_06492.measureReal_prod_eq_tsum_of_partition`,
  `Papers.arxiv_2408_06492.matrixCoker_augmentRows_zero_linearEquiv`,
  `Papers.arxiv_2408_06492.nonempty_matrixCoker_transpose_addEquiv_iff`.
* **Random matrix realizations**:
  `Papers.arxiv_2408_06492.haarProb_coker_augmentRows_eq_probDkStar`,
  `Papers.arxiv_2408_06492.haarProb_coker_augmentRow_eq_probDStar`,
  `Papers.arxiv_2408_06492.haarProb_coker_augmentCols_eq_probDk`,
  `Papers.arxiv_2408_06492.haarProb_coker_augmentCol_eq_probD`,
  `Papers.arxiv_2408_06492.haarProb_coker_augmentBorder_eq_probDelta0K`,
  `Papers.arxiv_2408_06492.haarProb_coker_augmentBorder1_eq_probDelta0`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* Section 1.2 and Section 1.3 (rank-$k$ Lemma L1457).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Openness of Cokernel Fibers, Partition Tonelli, and Structural Lemmas -/

section Helpers

private lemma isUnit_padicInt_of_toZModPow_one_eq_one {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZModPow 1 x = 1) : IsUnit x := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.one_lt⟩
  have hx0' : PadicInt.toZModPow 1 x ≠ 0 := by rw [hx]; exact one_ne_zero
  have hndvd : ¬ (p : ℤ_[p]) ^ 1 ∣ x :=
    (PadicInt.toZModPow_eq_zero_iff_dvd 1 x).not.mp hx0'
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero _)
  have hval : x.valuation = 0 := by
    by_contra hv
    have hge : 1 ≤ x.valuation := Nat.one_le_iff_ne_zero.mpr hv
    have hxspec := PadicInt.unitCoeff_spec hx0
    rw [← Nat.sub_add_cancel hge, pow_add, pow_one, mul_left_comm] at hxspec
    exact hndvd ⟨(PadicInt.unitCoeff hx0 : ℤ_[p]) * (p : ℤ_[p]) ^ (x.valuation - 1),
      by simpa [mul_comm, mul_assoc] using hxspec⟩
  have hxspec := PadicInt.unitCoeff_spec hx0
  rw [hval, pow_zero, mul_one] at hxspec
  rw [hxspec]
  exact (PadicInt.unitCoeff hx0).isUnit

/-- The set of square $p$-adic matrices whose cokernel is additively isomorphic to `Group0 G'` is
open in `Matrix (Fin m) (Fin m) ℤ_[p]`. -/
lemma isOpen_matrixCoker_addEquiv {p m : ℕ} [Fact p.Prime] (G' : X0 p) :
    IsOpen {A : Matrix (Fin m) (Fin m) ℤ_[p] | Nonempty (matrixCoker A ≃+ Group0 G')} := by
  rw [isOpen_iff_mem_nhds]
  rintro A₀ ⟨e₀⟩
  have hfin : Finite (matrixCoker A₀) := Finite.of_equiv _ e₀.symm.toEquiv
  have hA₀ : A₀.det ≠ 0 := finite_matrixCoker_iff_det_ne_zero.mp hfin
  let r : ℕ := A₀.det.valuation
  let u : ℤ_[p]ˣ := PadicInt.unitCoeff hA₀
  have hpow : (p : ℤ_[p]) ^ r = (u⁻¹ : ℤ_[p]ˣ) * A₀.det := by
    have hs := PadicInt.unitCoeff_spec hA₀
    calc
      (p : ℤ_[p]) ^ r = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ r) := by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = (u⁻¹ : ℤ_[p]ˣ) * A₀.det := by rw [← hs]
  let U : Set (Matrix (Fin m) (Fin m) ℤ_[p]) :=
    ⋂ (i : Fin m) (j : Fin m),
      {A | PadicInt.toZModPow (r + 1) (A i j) = PadicInt.toZModPow (r + 1) (A₀ i j)}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (isOpen_discrete ({PadicInt.toZModPow (r + 1) (A₀ i j)} :
      Set (ZMod (p ^ (r + 1))))).preimage
      ((PadicInt.continuous_toZModPow (r + 1)).comp (continuous_apply_apply i j))
  refine Filter.mem_of_superset (hU_open.mem_nhds (by simp [U])) fun A hA ↦ ?_
  have hdvd : ∀ i j, (p : ℤ_[p]) ^ (r + 1) ∣ (A - A₀) i j := fun i j ↦ by
    have hij := Set.mem_iInter.mp (Set.mem_iInter.mp hA i) j
    refine (PadicInt.toZModPow_eq_zero_iff_dvd (r + 1) _).mp ?_
    change PadicInt.toZModPow (r + 1) (A i j - A₀ i j) = 0
    rw [map_sub, hij, sub_self]
  choose E hE using fun i j ↦ hdvd i j
  have hAE : A - A₀ = ((p : ℤ_[p]) ^ (r + 1)) • Matrix.of E := by
    ext i j; simp [hE i j]
  let B : Matrix (Fin m) (Fin m) ℤ_[p] :=
    1 + (p : ℤ_[p]) • (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (A₀.adjugate * Matrix.of E))
  have hAB : A₀ * B = A := by
    have hmul : A₀ * B = A₀ + ((p : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ) * A₀.det) • Matrix.of E := by
      calc
        A₀ * B = A₀ * 1 +
            (p : ℤ_[p]) • (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (A₀ * (A₀.adjugate * Matrix.of E))) := by
          simp [B, Matrix.mul_add]
        _ = A₀ + ((p : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ)) • ((A₀ * A₀.adjugate) * Matrix.of E) := by
          rw [Matrix.mul_one, Matrix.mul_assoc, smul_smul]
        _ = A₀ + ((p : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ) * A₀.det) • Matrix.of E := by
          rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    have hcoeff : (p : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ) * A₀.det = (p : ℤ_[p]) ^ (r + 1) := by
      rw [mul_assoc, ← hpow, pow_succ']
    rw [hmul, hcoeff, ← hAE, add_sub_cancel]
  have hBmod : (PadicInt.toZModPow (p := p) 1).mapMatrix B = 1 := by
    ext i j
    have hp1 : PadicInt.toZModPow (p := p) 1 (p : ℤ_[p]) = 0 :=
      (PadicInt.toZModPow_eq_zero_iff_dvd 1 (p : ℤ_[p])).mpr (by rw [pow_one])
    simp [B, hp1, Matrix.one_apply, apply_ite (PadicInt.toZModPow (p := p) 1)]
  have hBdet : IsUnit B.det := isUnit_padicInt_of_toZModPow_one_eq_one <| by
    have hdet := congr_arg Matrix.det hBmod
    rw [← RingHom.map_det, Matrix.det_one] at hdet
    exact hdet
  have hrange : LinearMap.range A.mulVecLin = LinearMap.range A₀.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨B.mulVec x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨B⁻¹.mulVec x, ?_⟩⟩
    · rwa [Matrix.mulVec_mulVec, hAB]
    · rw [Matrix.mulVec_mulVec, ← hAB, Matrix.mul_assoc, Matrix.mul_nonsing_inv B hBdet,
        Matrix.mul_one, hx]
  exact ⟨(Submodule.quotEquivOfEq _ _ hrange).toAddEquiv.trans e₀⟩

private lemma isOpen_cokerPiSubmodule_addEquiv {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (G : X0 p) :
    IsOpen {h : Fin k → GroupK H |
      Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)} := by
  rw [isOpen_iff_mem_nhds]
  rintro h₀ ⟨e₀⟩
  let Q₀ := GroupK H ⧸ cokerPiSubmodule p k h₀
  have hfin : Finite Q₀ := Finite.of_equiv _ e₀.symm.toEquiv
  have hQP : IsAddPGroup p Q₀ := (injective_of_finite_quotient_cokerPiSubmodule H h₀ hfin).2
  let r : ℕ := G.part.1
  have hrQ : ∀ q : Q₀, (p ^ r) • q = 0 := fun q ↦ by
    have hord : addOrderOf (e₀ q) ∣ p ^ r := by
      rw [← natCard_group0 Fact.out G, Nat.card_eq_fintype_card]
      exact addOrderOf_dvd_card
    obtain ⟨m, hm⟩ := hord
    apply e₀.injective
    rw [map_nsmul, map_zero, hm, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  let U : Set (Fin k → GroupK H) :=
    (⋂ j : Fin k, {h | (h j).1 = (h₀ j).1}) ∩
      ⋂ (j : Fin k) (i : Fin k),
        {h | PadicInt.toZModPow (r + 1) ((h j).2 i) =
          PadicInt.toZModPow (r + 1) ((h₀ j).2 i)}
  have hU_open : IsOpen U := IsOpen.inter
    (isOpen_iInter_of_finite fun j ↦
      (isOpen_discrete ({(h₀ j).1} : Set (Group0 H.tors))).preimage
        (continuous_fst.comp (continuous_apply j)))
    (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun i ↦
      (isOpen_discrete ({PadicInt.toZModPow (r + 1) ((h₀ j).2 i)} :
        Set (ZMod (p ^ (r + 1))))).preimage
        ((PadicInt.continuous_toZModPow (r + 1)).comp
          ((continuous_apply i).comp (continuous_snd.comp (continuous_apply j)))))
  have hU_mem : h₀ ∈ U := ⟨Set.mem_iInter.mpr fun _ ↦ rfl,
    Set.mem_iInter.mpr fun _ ↦ Set.mem_iInter.mpr fun _ ↦ rfl⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun h hh ↦ ?_
  have hdvd : ∀ j i : Fin k, (p : ℤ_[p]) ^ (r + 1) ∣ ((h j).2 i - (h₀ j).2 i) := fun j i ↦ by
    have hji := Set.mem_iInter.mp (Set.mem_iInter.mp hh.2 j) i
    refine (PadicInt.toZModPow_eq_zero_iff_dvd (r + 1) _).mp ?_
    rw [map_sub, hji, sub_self]
  choose u hu using hdvd
  have hmem0 : ∀ j : Fin k, ((p : ℤ_[p]) ^ r • ((0 : Group0 H.tors), u j)) ∈
      cokerPiSubmodule p k h₀ := fun j ↦ by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, ← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul]
    exact hrQ _
  have hspan : ∀ j : Fin k, ∃ c : Fin k → ℤ_[p],
      ((p : ℤ_[p]) ^ r • ((0 : Group0 H.tors), u j)) = ∑ l : Fin k, c l • h₀ l := fun j ↦ by
    have hj := hmem0 j
    rw [cokerPiSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hj
    obtain ⟨c, hc⟩ := hj
    exact ⟨c, hc.symm⟩
  choose A hA using hspan
  let B : Matrix (Fin k) (Fin k) ℤ_[p] := 1 + (p : ℤ_[p]) • Matrix.of A
  have hB_eq : ∀ j : Fin k, h j = ∑ l : Fin k, B j l • h₀ l := fun j ↦ by
    have hdiff : h j - h₀ j =
        (p : ℤ_[p]) • ((p : ℤ_[p]) ^ r • ((0 : Group0 H.tors), u j)) := by
      have hj1 : (h j).1 = (h₀ j).1 := Set.mem_iInter.mp hh.1 j
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · change (h j).1 - (h₀ j).1 =
          (p : ℤ_[p]) • ((p : ℤ_[p]) ^ r • (0 : Group0 H.tors))
        rw [hj1, sub_self, smul_zero, smul_zero]
      · change (h j).2 i - (h₀ j).2 i = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ r * u j i)
        rw [hu j i, pow_succ', mul_assoc]
    calc
      h j = h₀ j + (h j - h₀ j) := (add_sub_cancel _ _).symm
      _ = h₀ j + (p : ℤ_[p]) • ∑ l : Fin k, A j l • h₀ l := by rw [hdiff, hA j]
      _ = ∑ l : Fin k, (if j = l then (1 : ℤ_[p]) else 0) • h₀ l +
            ∑ l : Fin k, ((p : ℤ_[p]) * A j l) • h₀ l := by
        rw [Finset.smul_sum]
        congr 1
        · rw [Finset.sum_eq_single j (fun l _ hjl ↦ by simp [hjl.symm]) (by simp)]
          simp
        · refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
      _ = ∑ l : Fin k, B j l • h₀ l := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← add_smul]
        simp [B, Matrix.one_apply]
  have hBmod : (PadicInt.toZModPow (p := p) 1).mapMatrix B = 1 := by
    ext i j
    have hp1 : PadicInt.toZModPow (p := p) 1 (p : ℤ_[p]) = 0 :=
      (PadicInt.toZModPow_eq_zero_iff_dvd 1 (p : ℤ_[p])).mpr (by rw [pow_one])
    simp [B, hp1, Matrix.one_apply, apply_ite (PadicInt.toZModPow (p := p) 1)]
  have hBdet : IsUnit B.det := isUnit_padicInt_of_toZModPow_one_eq_one <| by
    have hdet := congr_arg Matrix.det hBmod
    rw [← RingHom.map_det, Matrix.det_one] at hdet
    exact hdet
  have hsub_eq : cokerPiSubmodule p k h = cokerPiSubmodule p k h₀ := by
    apply le_antisymm
    · rw [cokerPiSubmodule_def, cokerPiSubmodule_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hB_eq j]
      exact Submodule.sum_mem _ fun l _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))
    · rw [cokerPiSubmodule_def, cokerPiSubmodule_def, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      have hinv : ∀ m : Fin k,
          (∑ j : Fin k, B⁻¹ l j * B j m) = (1 : Matrix (Fin k) (Fin k) ℤ_[p]) l m := fun m ↦
        congr_fun (congr_fun (Matrix.nonsing_inv_mul B hBdet) l) m
      have hl : h₀ l = ∑ j : Fin k, B⁻¹ l j • h j := by
        calc
          h₀ l = ∑ m : Fin k, (1 : Matrix (Fin k) (Fin k) ℤ_[p]) l m • h₀ m := by
            rw [Finset.sum_eq_single l (fun m _ hlm ↦ by simp [hlm.symm]) (by simp)]
            simp
          _ = ∑ m : Fin k, (∑ j : Fin k, B⁻¹ l j * B j m) • h₀ m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hinv m]
          _ = ∑ j : Fin k, B⁻¹ l j • ∑ m : Fin k, B j m • h₀ m := by
            simp_rw [Finset.sum_smul, mul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
          _ = ∑ j : Fin k, B⁻¹ l j • h j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← hB_eq j]
      rw [hl]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  change Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)
  rw [hsub_eq]
  exact ⟨e₀⟩

private lemma isOpen_augmentRows_extClass {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker M)) :
    IsOpen {V : Matrix (Fin k) (Fin n) ℤ_[p] | (augmentRowsShortExact hM V).extClass = c} := by
  obtain ⟨r, hr⟩ := exists_pow_smul_eq_zero_matrixCoker hM
  rw [isOpen_iff_mem_nhds]
  intro V₀ hV₀
  let U : Set (Matrix (Fin k) (Fin n) ℤ_[p]) :=
    ⋂ (i : Fin k) (j : Fin n),
      {V | PadicInt.toZModPow r (V i j) = PadicInt.toZModPow r (V₀ i j)}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    (isOpen_discrete ({PadicInt.toZModPow r (V₀ i j)} : Set (ZMod (p ^ r)))).preimage
      ((PadicInt.continuous_toZModPow r).comp (continuous_apply_apply i j))
  refine Filter.mem_of_superset (hU_open.mem_nhds (by simp [U])) fun V hV ↦ ?_
  have hdvd : ∀ i j, (p : ℤ_[p]) ^ r ∣ (V - V₀) i j := fun i j ↦ by
    have hij := Set.mem_iInter.mp (Set.mem_iInter.mp hV i) j
    refine (PadicInt.toZModPow_eq_zero_iff_dvd r _).mp ?_
    change PadicInt.toZModPow r (V i j - V₀ i j) = 0
    rw [map_sub, hij, sub_self]
  choose W hW using hdvd
  have hVW : V - V₀ = ((p : ℤ_[p]) ^ r) • Matrix.of W := by
    ext i j; simp [hW i j]
  have hchar : augmentRowsChar hM V = augmentRowsChar hM V₀ := by
    rw [← sub_add_cancel V V₀, augmentRowsChar_add, hVW,
      augmentRowsChar_pow_smul_eq_zero hM hr _, zero_add]
  change (augmentRowsShortExact hM V).extClass = c
  rw [augmentRows_extClass_eq hM V, hchar, ← augmentRows_extClass_eq hM V₀]
  exact hV₀

/-- The set of row-augmentation blocks `V` for which `matrixCoker (augmentRows M V)` is
`ℤ_[p]`-linearly isomorphic to `GroupK H` is open. -/
lemma isOpen_augmentRows_linearEquiv_groupK {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) (H : Xk p k) :
    IsOpen {V : Matrix (Fin k) (Fin n) ℤ_[p] |
      Nonempty (matrixCoker (augmentRows M V) ≃ₗ[ℤ_[p]] GroupK H)} := by
  rw [isOpen_iff_mem_nhds]
  intro V₀ hV₀
  refine Filter.mem_of_superset
    ((isOpen_augmentRows_extClass hM (augmentRowsShortExact hM V₀).extClass).mem_nhds rfl)
    fun V hV ↦ ?_
  obtain ⟨e⟩ := (extClass_eq_iff _ _).mp hV
  obtain ⟨e₀⟩ := hV₀
  exact ⟨e.equiv.trans e₀⟩

/-- Product probability evaluation by conditioning on a countable measurable partition `E` on
which the fiber probabilities are constant. -/
lemma measureReal_prod_eq_tsum_of_partition {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Countable ι]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {S : Set (Ω₁ × Ω₂)} (hS : MeasurableSet S)
    {E : ι → Set Ω₁} (hE_meas : ∀ i, MeasurableSet (E i))
    (hE_disj : Pairwise (Disjoint on E)) (hE_full : μ₁ (⋃ i, E i)ᶜ = 0)
    {c : ι → ℝ} (hc_nonneg : ∀ i, 0 ≤ c i)
    (hSlice : ∀ i, ∀ ω₁ ∈ E i, μ₂.real (Prod.mk ω₁ ⁻¹' S) = c i) :
    (μ₁.prod μ₂).real S = ∑' i : ι, μ₁.real (E i) * c i := by
  have hprod : (μ₁.prod μ₂) S = ∑' i : ι, μ₁ (E i) * ENNReal.ofReal (c i) := by
    rw [Measure.prod_apply hS]
    have hfull : ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S) ∂μ₁ =
        ∫⁻ ω₁ in ⋃ i, E i, μ₂ (Prod.mk ω₁ ⁻¹' S) ∂μ₁ := by
      have hadd := lintegral_add_compl (fun ω₁ ↦ μ₂ (Prod.mk ω₁ ⁻¹' S))
        (MeasurableSet.iUnion hE_meas) (μ := μ₁)
      rw [setLIntegral_measure_zero _ _ hE_full, add_zero] at hadd
      exact hadd.symm
    rw [hfull, lintegral_iUnion hE_meas hE_disj]
    refine tsum_congr fun i ↦ ?_
    have hcongr : ∫⁻ ω₁ in E i, μ₂ (Prod.mk ω₁ ⁻¹' S) ∂μ₁ =
        ∫⁻ _ in E i, ENNReal.ofReal (c i) ∂μ₁ := by
      refine setLIntegral_congr_fun (hE_meas i) fun ω₁ hω₁ ↦ ?_
      rw [← hSlice i ω₁ hω₁, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
    rw [hcongr, setLIntegral_const, mul_comm]
  have hne_top : ∀ i : ι, μ₁ (E i) * ENNReal.ofReal (c i) ≠ ⊤ := fun i ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  rw [Measure.real_def, hprod, ENNReal.tsum_toReal_eq hne_top]
  refine tsum_congr fun i ↦ ?_
  rw [ENNReal.toReal_mul, ← Measure.real_def, ENNReal.toReal_ofReal (hc_nonneg i)]

/-- Appending $k$ zero rows to a $p$-adic matrix `A` adds a direct summand $\mathbb{Z}_p^k$ to its
cokernel. -/
lemma matrixCoker_augmentRows_zero_linearEquiv {p m n k : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) ℤ_[p]) :
    Nonempty (matrixCoker (augmentRows A (0 : Matrix (Fin k) (Fin n) ℤ_[p])) ≃ₗ[ℤ_[p]]
      matrixCoker A × (Fin k → ℤ_[p])) := by
  let f : (Fin (m + k) → ℤ_[p]) →ₗ[ℤ_[p]] (matrixCoker A × (Fin k → ℤ_[p])) :=
    { toFun := fun y ↦
        (Submodule.Quotient.mk (fun i ↦ y (Fin.castAdd k i)), fun j ↦ y (Fin.natAdd m j))
      map_add' := fun _ _ ↦ Prod.ext (by
        dsimp only [Prod.fst_add]
        rw [← Submodule.Quotient.mk_add]
        rfl) rfl
      map_smul' := fun _ _ ↦ Prod.ext (by
        dsimp only [Prod.smul_fst, RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        rfl) rfl }
  have hsurj : Surjective f := fun ⟨q, u⟩ ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨Fin.addCases y u, Prod.ext ?_ (funext fun j ↦ by simp [f])⟩
    change Submodule.Quotient.mk (fun i ↦ Fin.addCases y u (Fin.castAdd k i)) =
      Submodule.Quotient.mk y
    congr 1; funext i; simp
  have hker : LinearMap.ker f =
      LinearMap.range (augmentRows A (0 : Matrix (Fin k) (Fin n) ℤ_[p])).mulVecLin := by
    ext y
    rw [LinearMap.mem_ker, Prod.ext_iff, LinearMap.mem_range]
    change (Submodule.Quotient.mk (fun i ↦ y (Fin.castAdd k i)) = 0 ∧
        (fun j ↦ y (Fin.natAdd m j)) = 0) ↔
      ∃ x : Fin n → ℤ_[p],
        (augmentRows A (0 : Matrix (Fin k) (Fin n) ℤ_[p])).mulVecLin x = y
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨x, hx⟩, hu⟩
      refine ⟨x, funext fun r ↦ ?_⟩
      induction r using Fin.addCases with
      | left i =>
        have hi := congr_fun hx i
        simpa [Matrix.mulVec, dotProduct] using hi
      | right j =>
        have hj := congr_fun hu j
        simpa [Matrix.mulVec, dotProduct] using hj.symm
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x, funext fun i ↦ ?_⟩, funext fun j ↦ ?_⟩
      · change ∑ l : Fin n, A i l * x l =
          ∑ l : Fin n,
            augmentRows A (0 : Matrix (Fin k) (Fin n) ℤ_[p]) (Fin.castAdd k i) l * x l
        simp
      · change ∑ l : Fin n, augmentRows A (0 : Matrix (Fin k) (Fin n) ℤ_[p])
          (Fin.natAdd m j) l * x l = 0
        simp
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)⟩

/-- A square $p$-adic matrix `A` has cokernel isomorphic to `Group0 G'` if and only if its
transpose `A.transpose` does. -/
lemma nonempty_matrixCoker_transpose_addEquiv_iff {p m : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin m) ℤ_[p]) (G' : X0 p) :
    Nonempty (matrixCoker A ≃+ Group0 G') ↔
      Nonempty (matrixCoker A.transpose ≃+ Group0 G') := by
  constructor
  · rintro ⟨e⟩
    have hA : A.det ≠ 0 :=
      finite_matrixCoker_iff_det_ne_zero.mp (Finite.of_equiv _ e.symm.toEquiv)
    obtain ⟨et⟩ := nonempty_matrixCoker_transpose_addEquiv hA
    exact ⟨et.trans e⟩
  · rintro ⟨e⟩
    have hAt : A.transpose.det ≠ 0 :=
      finite_matrixCoker_iff_det_ne_zero.mp (Finite.of_equiv _ e.symm.toEquiv)
    have hA : A.det ≠ 0 := by rwa [← Matrix.det_transpose]
    obtain ⟨et⟩ := nonempty_matrixCoker_transpose_addEquiv hA
    exact ⟨et.symm.trans e⟩

private lemma continuous_matrix_entry {m n R : Type*} [TopologicalSpace R] (i : m) (j : n) :
    Continuous fun A : Matrix m n R ↦ A i j :=
  continuous_apply_apply i j

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    convert (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) using 1
    funext a
    exact Finset.sum_insert hi

private lemma padic_linear_to_group0_continuous {p m : ℕ} [Fact p.Prime] {G : X0 p}
    (φ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Group0 G) : Continuous φ := by
  rw [continuous_discrete_rng]
  intro g
  rw [isOpen_iff_mem_nhds]
  intro y₀ hy₀
  have hr : ∀ z : Group0 G, (p ^ G.part.1) • z = 0 := fun z ↦ by
    have hord : addOrderOf z ∣ p ^ G.part.1 := by
      rw [← natCard_group0 Fact.out G, Nat.card_eq_fintype_card]
      exact addOrderOf_dvd_card
    obtain ⟨k, hk⟩ := hord
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  let U : Set (Fin m → ℤ_[p]) :=
    ⋂ i : Fin m, {y | PadicInt.toZModPow G.part.1 (y i) = PadicInt.toZModPow G.part.1 (y₀ i)}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    (isOpen_discrete ({PadicInt.toZModPow G.part.1 (y₀ i)} :
      Set (ZMod (p ^ G.part.1)))).preimage
      ((PadicInt.continuous_toZModPow G.part.1).comp (continuous_apply i))
  refine Filter.mem_of_superset (hU_open.mem_nhds (by simp [U])) fun y hy ↦ ?_
  have hdvd : ∀ i, (p : ℤ_[p]) ^ G.part.1 ∣ (y - y₀) i := fun i ↦ by
    have hi := Set.mem_iInter.mp hy i
    refine (PadicInt.toZModPow_eq_zero_iff_dvd G.part.1 _).mp ?_
    change PadicInt.toZModPow G.part.1 (y i - y₀ i) = 0
    rw [map_sub, hi, sub_self]
  choose w hw using hdvd
  have hdiff : y - y₀ = ((p : ℤ_[p]) ^ G.part.1) • w := funext fun i ↦ hw i
  have hφ0 : φ (y - y₀) = 0 := by
    rw [hdiff, map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hr]
  change φ y = g
  rw [← sub_add_cancel y y₀, map_add, hφ0, zero_add]
  exact hy₀

private lemma padic_linear_to_pi_continuous {p m k : ℕ} [Fact p.Prime]
    (ψ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k → ℤ_[p])) : Continuous ψ := by
  refine continuous_pi fun j ↦ ?_
  have hrepr : (fun y : Fin m → ℤ_[p] ↦ ψ y j) =
      fun y ↦ ∑ i : Fin m, y i * ψ (Pi.single i 1) j := by
    funext y
    have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : ℤ_[p]) := by
      funext i; simp [Pi.single_apply]
    conv_lhs => rw [hy, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hrepr]
  exact continuous_finset_sum' (f := fun i (y : Fin m → ℤ_[p]) ↦ y i * ψ (Pi.single i 1) j)
    Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const

end Helpers

/-! ### 2. Random Matrix Realizations of $d^{*k}$, $d^k$, $\Delta_0^{\mathbb{Z}_p^k}$,
$d^*$, $d$, and $\Delta_0$ -/

section RandomMatrixRealizations

/-- **Lemma 1.2(a) (`\label{thm:operatorsandrandommatrices}`, rank-$k$)**: For nonsingular
$M \in M_n(\mathbb{Z}_p)$ with cokernel isomorphic to `Group0 G`, the Haar probability that
$\mathrm{coker}(\mathrm{augmentRows}\,M\,V) \simeq_{\mathbb{Z}_p} \mathrm{GroupK}\,H$ equals
$d^{*k}(G, H)$. -/
theorem haarProb_coker_augmentRows_eq_probDkStar {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {G : X0 p}
    (eG : matrixCoker M ≃+ Group0 G) (H : Xk p k) :
    (haarProb (Matrix (Fin k) (Fin n) ℤ_[p])).real
        {V | Nonempty (matrixCoker (augmentRows M V) ≃ₗ[ℤ_[p]] GroupK H)} =
      probDkStar p k G H := by
  classical
  have hP := isAddPGroup_matrixCoker_of_det_ne_zero hM
  let eGLin : matrixCoker M ≃ₗ[ℤ_[p]] Group0 G :=
    (padicLinearEquivEquivAddEquiv hP).symm eG
  let pushSeq : Matrix (Fin k) (Fin n) ℤ_[p] →
      (V : Matrix (Fin k) (Fin n) ℤ_[p]) →
        ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker (augmentRows M V)) (Group0 G) :=
    fun _ V ↦
      { inj := (augmentRowsShortExact hM V).inj
        proj := eGLin.toLinearMap.comp (augmentRowsShortExact hM V).proj
        inj_injective := (augmentRowsShortExact hM V).inj_injective
        proj_surjective := eGLin.surjective.comp (augmentRowsShortExact hM V).proj_surjective
        range_eq_ker := by
          rw [(augmentRowsShortExact hM V).range_eq_ker]
          ext x
          simp }
  let Φ : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker M) ≃
      ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) :=
    { toFun := ExtClass.pullback eGLin.symm.toLinearMap
      invFun := ExtClass.pullback eGLin.toLinearMap
      left_inv := fun c ↦ by
        rw [← ExtClass.pullback_comp]
        have hid : eGLin.symm.toLinearMap.comp eGLin.toLinearMap = LinearMap.id := by
          ext z; simp
        simp [hid]
      right_inv := fun c ↦ by
        rw [← ExtClass.pullback_comp]
        have hid : eGLin.toLinearMap.comp eGLin.symm.toLinearMap = LinearMap.id := by
          ext z; simp
        simp [hid] }
  have hpush_ext : ∀ V, (pushSeq V V).extClass = Φ (augmentRowsShortExact hM V).extClass :=
    fun V ↦ by
      let S := augmentRowsShortExact hM V
      change (pushSeq V V).extClass = ExtClass.pullback eGLin.symm.toLinearMap S.extClass
      rw [ExtClass.pullback_extClass, extClass_eq_iff]
      exact ⟨{
        equiv :=
          { toFun := fun x ↦ ⟨(eGLin (S.proj x), x),
              ShortExactExt.mem_pullbackSubmodule.mpr (eGLin.symm_apply_apply _).symm⟩
            invFun := fun p ↦ p.1.2
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨g, y⟩, hy⟩ ↦ Subtype.ext <| Prod.ext
              ((congr_arg eGLin (ShortExactExt.mem_pullbackSubmodule.mp hy)).trans
                (eGLin.apply_symm_apply g)) rfl
            map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext (by simp) rfl
            map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (by simp) rfl }
        comp_inj := LinearMap.ext fun n ↦ Subtype.ext <| by
          rw [ShortExactExt.coe_pullbackLinear_inj]
          exact Prod.ext (by change eGLin (S.proj (S.inj n)) = 0; rw [S.proj_inj, map_zero]) rfl
        proj_comp := LinearMap.ext fun _ ↦ ShortExactExt.pullbackLinear_proj_apply S _ _ }⟩
  let _ : Fintype (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) := Fintype.ofFinite _
  let FH : Finset (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) :=
    Finset.univ.filter fun c ↦ midClassK p k G c = H
  have hset : {V : Matrix (Fin k) (Fin n) ℤ_[p] |
        Nonempty (matrixCoker (augmentRows M V) ≃ₗ[ℤ_[p]] GroupK H)} =
      ⋃ c ∈ FH, {V | (augmentRowsShortExact hM V).extClass = Φ.symm c} := by
    ext V
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      FH]
    rw [← midClassK_extClass (pushSeq V V) H, hpush_ext V]
    exact ⟨fun hc ↦ ⟨Φ (augmentRowsShortExact hM V).extClass, hc, (Φ.symm_apply_apply _).symm⟩,
      fun ⟨c, hc, hVc⟩ ↦ by rwa [Φ.eq_symm_apply.mp hVc]⟩
  have hmeas : ∀ c ∈ FH, MeasurableSet {V : Matrix (Fin k) (Fin n) ℤ_[p] |
      (augmentRowsShortExact hM V).extClass = Φ.symm c} :=
    fun c _ ↦ (isOpen_augmentRows_extClass hM (Φ.symm c)).measurableSet
  have hdisj : Set.PairwiseDisjoint (FH : Set (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)))
      fun c ↦ {V | (augmentRowsShortExact hM V).extClass = Φ.symm c} := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro V h1 h2
    exact hne (Φ.symm.injective (h1.symm.trans h2))
  have hreal_sum :
      (haarProb (Matrix (Fin k) (Fin n) ℤ_[p])).real
          (⋃ c ∈ FH, {V | (augmentRowsShortExact hM V).extClass = Φ.symm c}) =
        ∑ c ∈ FH, (haarProb (Matrix (Fin k) (Fin n) ℤ_[p])).real
          {V | (augmentRowsShortExact hM V).extClass = Φ.symm c} := by
    rw [Measure.real_def, measure_biUnion_finset hdisj hmeas,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  rw [hset, hreal_sum]
  simp_rw [haarProb_augmentRows_extClass_eq hM]
  have hcard_ext : Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker M)) =
      (Nat.card (Group0 G)) ^ k := by
    rw [Nat.card_congr Φ, natCard_extClass_padic_pi G]
  have hcard_FH : (FH.card : ℝ) =
      Nat.card {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) // midClassK p k G c = H} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_ext, hcard_FH, Nat.cast_pow, probDkStar_def,
    div_eq_mul_inv]

/-- **Theorem 1.1(a)**: Rank-1 specialization of
`haarProb_coker_augmentRows_eq_probDkStar` to `augmentRow M v` and `probDStar p G H`. -/
theorem haarProb_coker_augmentRow_eq_probDStar {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {G : X0 p}
    (eG : matrixCoker M ≃+ Group0 G) (H : Xk p 1) :
    (haarProb (Fin n → ℤ_[p])).real
        {v | Nonempty (matrixCoker (augmentRow M v) ≃ₗ[ℤ_[p]] GroupK H)} =
      probDStar p G H := by
  let eRow : (Fin n → ℤ_[p]) ≃+ Matrix (Fin 1) (Fin n) ℤ_[p] :=
    { toFun := fun v ↦ Matrix.of fun _ j ↦ v j
      invFun := fun V j ↦ V 0 j
      left_inv := fun _ ↦ rfl
      right_inv := fun V ↦ by ext i j; fin_cases i; rfl
      map_add' := fun _ _ ↦ rfl }
  have he_cont : Continuous eRow :=
    continuous_matrixOf.mpr <| continuous_pi fun _ ↦ continuous_pi fun j ↦ continuous_apply j
  have hmap := haarProb_map_addEquiv eRow he_cont
  have hset :
      {v : Fin n → ℤ_[p] | Nonempty (matrixCoker (augmentRow M v) ≃ₗ[ℤ_[p]] GroupK H)} =
        eRow ⁻¹' {V | Nonempty (matrixCoker (augmentRows M V) ≃ₗ[ℤ_[p]] GroupK H)} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [augmentRow_eq_augmentRows]
    rfl
  rw [hset, Measure.real_def,
    ← Measure.map_apply he_cont.measurable
      (isOpen_augmentRows_linearEquiv_groupK hM H).measurableSet,
    hmap, ← Measure.real_def, haarProb_coker_augmentRows_eq_probDkStar hM eG H, probDStar_apply]

private lemma nonempty_matrixCoker_augmentCols_iff {p m n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin m) (Fin n) ℤ_[p]} {H : Xk p k}
    (eH : matrixCoker M ≃ₗ[ℤ_[p]] GroupK H) (G : X0 p) (W : Matrix (Fin m) (Fin k) ℤ_[p]) :
    Nonempty (matrixCoker (augmentCols M W) ≃+ Group0 G) ↔
      Nonempty ((GroupK H ⧸ cokerPiSubmodule p k
        (fun j : Fin k ↦ eH ((LinearMap.range M.mulVecLin).mkQ (fun i ↦ W i j)))) ≃+ Group0 G) := by
  let K₁ : Submodule ℤ_[p] (Fin m → ℤ_[p]) := LinearMap.range M.mulVecLin
  let K₂ : Submodule ℤ_[p] (Fin m → ℤ_[p]) :=
    Submodule.span ℤ_[p] (Set.range fun j : Fin k ↦ fun i : Fin m ↦ W i j)
  have hrange : LinearMap.range (augmentCols M W).mulVecLin = K₁ ⊔ K₂ := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      let x : Fin n → ℤ_[p] := fun j ↦ z (Fin.castAdd k j)
      let u : Fin k → ℤ_[p] := fun j ↦ z (Fin.natAdd n j)
      have hsum : (augmentCols M W).mulVecLin z =
          M.mulVecLin x + ∑ j : Fin k, u j • (fun i ↦ W i j) := by
        funext i
        change ∑ j : Fin (n + k), (augmentCols M W) i j * z j = _
        rw [Fin.sum_univ_add, Pi.add_apply, Finset.sum_apply]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [x]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [u, mul_comm]
      rw [hsum]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ (Submodule.sum_mem _ fun j _ ↦ ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨x, rfl⟩
        refine ⟨Fin.addCases x 0, funext fun i ↦ ?_⟩
        change ∑ j : Fin (n + k), (augmentCols M W) i j * (Fin.addCases x 0 j) =
          ∑ j : Fin n, M i j * x j
        rw [Fin.sum_univ_add]
        simp
      · rintro _ ⟨j₀, rfl⟩
        refine ⟨Fin.addCases 0 (Pi.single j₀ 1), funext fun i ↦ ?_⟩
        change ∑ j : Fin (n + k),
          (augmentCols M W) i j * (Fin.addCases 0 (Pi.single j₀ 1) j) = W i j₀
        rw [Fin.sum_univ_add]
        simp [Pi.single_apply]
  have hsup_map : (K₁ ⊔ K₂).map K₁.mkQ = K₂.map K₁.mkQ := by
    rw [Submodule.map_sup, sup_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K₁).mpr hx]
    exact zero_mem _
  have hmap_span : (K₂.map K₁.mkQ).map eH.toLinearMap =
      cokerPiSubmodule p k (fun j : Fin k ↦ eH (K₁.mkQ (fun i ↦ W i j))) := by
    rw [Submodule.map_span, Submodule.map_span, cokerPiSubmodule_def]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
    exact ⟨fun ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, hy⟩ ↦ ⟨j, hy⟩,
      fun ⟨j, hj⟩ ↦ ⟨K₁.mkQ (fun i ↦ W i j), ⟨_, ⟨j, rfl⟩, rfl⟩, hj⟩⟩
  have hcoker : Nonempty (matrixCoker (augmentCols M W) ≃ₗ[ℤ_[p]]
      (GroupK H ⧸ cokerPiSubmodule p k (fun j : Fin k ↦ eH (K₁.mkQ (fun i ↦ W i j))))) := by
    let e₁ := (Submodule.quotEquivOfEq _ _ hrange).trans
      (Submodule.quotientQuotientEquivQuotient K₁ (K₁ ⊔ K₂) le_sup_left).symm
    let e₂ := Submodule.Quotient.equiv ((K₁ ⊔ K₂).map K₁.mkQ)
      (cokerPiSubmodule p k (fun j : Fin k ↦ eH (K₁.mkQ (fun i ↦ W i j)))) eH
      (by rw [hsup_map, hmap_span])
    exact ⟨e₁.trans e₂⟩
  obtain ⟨e⟩ := hcoker
  exact ⟨fun ⟨a⟩ ↦ ⟨e.symm.toAddEquiv.trans a⟩, fun ⟨a⟩ ↦ ⟨e.toAddEquiv.trans a⟩⟩

/-- **Lemma 1.2(b) (`\label{thm:operatorsandrandommatrices}`, rank-$k$)**: For any
$M \in M_{m,n}(\mathbb{Z}_p)$ with $\mathrm{coker}(M) \simeq_{\mathbb{Z}_p} \mathrm{GroupK}\,H$,
the Haar probability that $\mathrm{coker}(\mathrm{augmentCols}\,M\,W) \simeq \mathrm{Group0}\,G$
equals $d^k(H, G)$. -/
theorem haarProb_coker_augmentCols_eq_probDk {p m n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin m) (Fin n) ℤ_[p]} {H : Xk p k}
    (eH : matrixCoker M ≃ₗ[ℤ_[p]] GroupK H) (G : X0 p) :
    (haarProb (Matrix (Fin m) (Fin k) ℤ_[p])).real
        {W | Nonempty (matrixCoker (augmentCols M W) ≃+ Group0 G)} =
      probDk p k H G := by
  let K₁ : Submodule ℤ_[p] (Fin m → ℤ_[p]) := LinearMap.range M.mulVecLin
  let q : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] GroupK H := eH.toLinearMap.comp K₁.mkQ
  have hq_surj : Surjective q := eH.surjective.comp K₁.mkQ_surjective
  have hq_cont : Continuous q := by
    let q₁ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Group0 H.tors :=
      (LinearMap.fst ℤ_[p] (Group0 H.tors) (Fin k → ℤ_[p])).comp q
    let q₂ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
      (LinearMap.snd ℤ_[p] (Group0 H.tors) (Fin k → ℤ_[p])).comp q
    exact (padic_linear_to_group0_continuous q₁).prodMk (padic_linear_to_pi_continuous q₂)
  let Φ : Matrix (Fin m) (Fin k) ℤ_[p] →+ (Fin k → GroupK H) :=
    { toFun := fun W j ↦ q (fun i ↦ W i j)
      map_zero' := funext fun _ ↦ map_zero q
      map_add' := fun W₁ W₂ ↦ funext fun j ↦ map_add q _ _ }
  have hΦ_cont : Continuous Φ := continuous_pi fun j ↦
    hq_cont.comp (continuous_pi fun i ↦ continuous_matrix_entry i j)
  have hΦ_surj : Surjective Φ := fun h ↦ by
    choose w hw using fun j ↦ hq_surj (h j)
    refine ⟨Matrix.of fun i j ↦ w j i, funext fun j ↦ ?_⟩
    exact hw j
  have hmap := haarProb_map_of_surjective Φ hΦ_cont hΦ_surj
  have hset : {W : Matrix (Fin m) (Fin k) ℤ_[p] |
        Nonempty (matrixCoker (augmentCols M W) ≃+ Group0 G)} =
      Φ ⁻¹' {h | Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)} := by
    ext W
    exact nonempty_matrixCoker_augmentCols_iff eH G W
  rw [hset, Measure.real_def,
    ← Measure.map_apply hΦ_cont.measurable (isOpen_cokerPiSubmodule_addEquiv H G).measurableSet,
    hmap, ← Measure.real_def, probDk_def]

/-- **Theorem 1.1(b)**: Rank-1 specialization of
`haarProb_coker_augmentCols_eq_probDk` to `augmentCol M w` and `probD p H G`. -/
theorem haarProb_coker_augmentCol_eq_probD {p m n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin m) (Fin n) ℤ_[p]} {H : Xk p 1}
    (eH : matrixCoker M ≃ₗ[ℤ_[p]] GroupK H) (G : X0 p) :
    (haarProb (Fin m → ℤ_[p])).real
        {w | Nonempty (matrixCoker (augmentCol M w) ≃+ Group0 G)} =
      probD p H G := by
  let eCol : (Fin m → ℤ_[p]) ≃+ Matrix (Fin m) (Fin 1) ℤ_[p] :=
    { toFun := fun w ↦ Matrix.of fun i _ ↦ w i
      invFun := fun W i ↦ W i 0
      left_inv := fun _ ↦ rfl
      right_inv := fun W ↦ by ext i j; fin_cases j; rfl
      map_add' := fun _ _ ↦ rfl }
  have he_cont : Continuous eCol :=
    continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun _ ↦ continuous_apply i
  have hmap := haarProb_map_addEquiv eCol he_cont
  have hset : {w : Fin m → ℤ_[p] | Nonempty (matrixCoker (augmentCol M w) ≃+ Group0 G)} =
      eCol ⁻¹' {W | Nonempty (matrixCoker (augmentCols M W) ≃+ Group0 G)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [augmentCol_eq_augmentCols]
    rfl
  have hmeas_W : MeasurableSet
      {W : Matrix (Fin m) (Fin 1) ℤ_[p] |
        Nonempty (matrixCoker (augmentCols M W) ≃+ Group0 G)} := by
    let q : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] GroupK H :=
      eH.toLinearMap.comp (LinearMap.range M.mulVecLin).mkQ
    let Φ : Matrix (Fin m) (Fin 1) ℤ_[p] → Fin 1 → GroupK H :=
      fun W j ↦ q (fun i ↦ W i j)
    have hq_cont : Continuous q := by
      let q₁ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Group0 H.tors :=
        (LinearMap.fst ℤ_[p] (Group0 H.tors) (Fin 1 → ℤ_[p])).comp q
      let q₂ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 1 → ℤ_[p]) :=
        (LinearMap.snd ℤ_[p] (Group0 H.tors) (Fin 1 → ℤ_[p])).comp q
      exact (padic_linear_to_group0_continuous q₁).prodMk (padic_linear_to_pi_continuous q₂)
    have hΦ_cont : Continuous Φ := continuous_pi fun j ↦
      hq_cont.comp (continuous_pi fun i ↦ continuous_matrix_entry i j)
    have hpre : {W : Matrix (Fin m) (Fin 1) ℤ_[p] |
          Nonempty (matrixCoker (augmentCols M W) ≃+ Group0 G)} =
        Φ ⁻¹' {h | Nonempty ((GroupK H ⧸ cokerPiSubmodule p 1 h) ≃+ Group0 G)} := by
      ext W
      exact nonempty_matrixCoker_augmentCols_iff eH G W
    rw [hpre]
    exact ((isOpen_cokerPiSubmodule_addEquiv H G).preimage hΦ_cont).measurableSet
  rw [hset, Measure.real_def, ← Measure.map_apply he_cont.measurable hmeas_W, hmap,
    ← Measure.real_def, haarProb_coker_augmentCols_eq_probDk eH G, probD_apply]

/-- **Lemma 1.2(c) (`\label{thm:operatorsandrandommatrices}`, rank-$k$)**: For nonsingular
$M \in M_n(\mathbb{Z}_p)$ with cokernel isomorphic to `Group0 G`, the Haar probability that
$\mathrm{coker}(\mathrm{augmentBorder}\,M\,W\,V\,U) \simeq \mathrm{Group0}\,G'$ equals
$\Delta_0^{\mathbb{Z}_p^k}(G, G')$. -/
theorem haarProb_coker_augmentBorder_eq_probDelta0K {p n k : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {G : X0 p}
    (eG : matrixCoker M ≃+ Group0 G) (G' : X0 p) :
    (haarProb ((Matrix (Fin n) (Fin k) ℤ_[p] × Matrix (Fin k) (Fin n) ℤ_[p]) ×
        Matrix (Fin k) (Fin k) ℤ_[p])).real
        {x | Nonempty (matrixCoker (augmentBorder M x.1.1 x.1.2 x.2) ≃+ Group0 G')} =
      probDelta0K p k G G' := by
  let eRearr : ((Matrix (Fin n) (Fin k) ℤ_[p] × Matrix (Fin k) (Fin n) ℤ_[p]) ×
        Matrix (Fin k) (Fin k) ℤ_[p]) ≃+
      (Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin (n + k)) (Fin k) ℤ_[p]) :=
    { toFun := fun x ↦ (x.1.2, augmentRows x.1.1 x.2)
      invFun := fun y ↦
        ((Matrix.of fun i j ↦ y.2 (Fin.castAdd k i) j, y.1),
         Matrix.of fun i j ↦ y.2 (Fin.natAdd n i) j)
      left_inv := fun ⟨⟨W, V⟩, U⟩ ↦
        Prod.ext (Prod.ext (by ext i j; simp) rfl) (by ext i j; simp)
      right_inv := fun ⟨V, Z⟩ ↦ Prod.ext rfl (by
        ext i j; induction i using Fin.addCases <;> simp)
      map_add' := fun _ _ ↦ Prod.ext rfl (by ext i j; induction i using Fin.addCases <;> simp) }
  have he_cont : Continuous eRearr := by
    refine Continuous.prodMk (continuous_snd.comp continuous_fst) ?_
    refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    induction i using Fin.addCases with
    | left i =>
      simp only [augmentRows_castAdd]
      exact (continuous_matrix_entry i j).comp (continuous_fst.comp continuous_fst)
    | right i =>
      simp only [augmentRows_natAdd]
      exact (continuous_matrix_entry i j).comp continuous_snd
  have hmap := haarProb_map_addEquiv eRearr he_cont
  let S : Set (Matrix (Fin k) (Fin n) ℤ_[p] × Matrix (Fin (n + k)) (Fin k) ℤ_[p]) :=
    {y | Nonempty (matrixCoker (augmentCols (augmentRows M y.1) y.2) ≃+ Group0 G')}
  have hS_open : IsOpen S := by
    have hcont : Continuous (fun y : Matrix (Fin k) (Fin n) ℤ_[p] ×
        Matrix (Fin (n + k)) (Fin k) ℤ_[p] ↦ augmentCols (augmentRows M y.1) y.2) := by
      refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      induction j using Fin.addCases with
      | left j =>
        induction i using Fin.addCases with
        | left i => simpa only [augmentCols_castAdd, augmentRows_castAdd] using continuous_const
        | right i =>
          simp only [augmentCols_castAdd, augmentRows_natAdd]
          exact (continuous_matrix_entry i j).comp continuous_fst
      | right j =>
        simp only [augmentCols_natAdd]
        exact (continuous_matrix_entry i j).comp continuous_snd
    exact (isOpen_matrixCoker_addEquiv G').preimage hcont
  have hset : {x : (Matrix (Fin n) (Fin k) ℤ_[p] × Matrix (Fin k) (Fin n) ℤ_[p]) ×
        Matrix (Fin k) (Fin k) ℤ_[p] |
        Nonempty (matrixCoker (augmentBorder M x.1.1 x.1.2 x.2) ≃+ Group0 G')} =
      eRearr ⁻¹' S := by
    ext ⟨⟨W, V⟩, U⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, eRearr]
    rw [augmentBorder_eq_augmentCols_augmentRows]
    rfl
  rw [hset, Measure.real_def, ← Measure.map_apply he_cont.measurable hS_open.measurableSet,
    hmap, ← haarProb_prod, ← Measure.real_def]
  let E : Xk p k → Set (Matrix (Fin k) (Fin n) ℤ_[p]) :=
    fun H ↦ {V | Nonempty (matrixCoker (augmentRows M V) ≃ₗ[ℤ_[p]] GroupK H)}
  have hE_meas : ∀ H, MeasurableSet (E H) :=
    fun H ↦ (isOpen_augmentRows_linearEquiv_groupK hM H).measurableSet
  have hE_disj : Pairwise (Disjoint on E) := fun H₁ H₂ hne ↦ by
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro V ⟨e₁⟩ ⟨e₂⟩
    exact hne ((existsUnique_xk_linearEquiv (isFGPadicModuleOfRank_groupK H₁)).unique
      ⟨LinearEquiv.refl _ _⟩ ⟨e₁.symm.trans e₂⟩)
  have hcover : (⋃ H : Xk p k, E H) = Set.univ := by
    refine Set.eq_univ_of_forall fun V ↦ Set.mem_iUnion.mpr ?_
    have hP := isAddPGroup_matrixCoker_of_det_ne_zero hM
    let eGLin : matrixCoker M ≃ₗ[ℤ_[p]] Group0 G :=
      (padicLinearEquivEquivAddEquiv hP).symm eG
    let S' : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) (matrixCoker (augmentRows M V)) (Group0 G) :=
      { inj := (augmentRowsShortExact hM V).inj
        proj := eGLin.toLinearMap.comp (augmentRowsShortExact hM V).proj
        inj_injective := (augmentRowsShortExact hM V).inj_injective
        proj_surjective := eGLin.surjective.comp (augmentRowsShortExact hM V).proj_surjective
        range_eq_ker := by
          rw [(augmentRowsShortExact hM V).range_eq_ker]; ext x; simp }
    let H := midClassK p k G S'.extClass
    exact ⟨H, (midClassK_extClass S' H).mp rfl⟩
  have hE_full : haarProb (Matrix (Fin k) (Fin n) ℤ_[p]) (⋃ H : Xk p k, E H)ᶜ = 0 := by
    rw [hcover, Set.compl_univ, measure_empty]
  have hSlice : ∀ H : Xk p k, ∀ V ∈ E H,
      (haarProb (Matrix (Fin (n + k)) (Fin k) ℤ_[p])).real (Prod.mk V ⁻¹' S) =
        probDk p k H G' := fun H V ⟨eH⟩ ↦
    haarProb_coker_augmentCols_eq_probDk eH G'
  rw [measureReal_prod_eq_tsum_of_partition _ _ hS_open.measurableSet hE_meas hE_disj hE_full
    (fun H ↦ probDk_nonneg H G') hSlice, probDelta0K_def]
  refine tsum_congr fun H ↦ ?_
  rw [haarProb_coker_augmentRows_eq_probDkStar hM eG H]

/-- **Theorem 1.1(c)**: Rank-1 specialization of
`haarProb_coker_augmentBorder_eq_probDelta0K` to `augmentBorder1` and `probDelta0`. -/
theorem haarProb_coker_augmentBorder1_eq_probDelta0 {p n : ℕ} [Fact p.Prime]
    {M : Matrix (Fin n) (Fin n) ℤ_[p]} (hM : M.det ≠ 0) {G : X0 p}
    (eG : matrixCoker M ≃+ Group0 G) (G' : X0 p) :
    (haarProb (((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) × ℤ_[p])).real
        {x | Nonempty (matrixCoker (augmentBorder1 M x.1.1 x.1.2 x.2) ≃+ Group0 G')} =
      probDelta0 p G G' := by
  let e : (((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) × ℤ_[p]) ≃+
      ((Matrix (Fin n) (Fin 1) ℤ_[p] × Matrix (Fin 1) (Fin n) ℤ_[p]) ×
        Matrix (Fin 1) (Fin 1) ℤ_[p]) :=
    { toFun := fun x ↦
        ((Matrix.of fun i _ ↦ x.1.1 i, Matrix.of fun _ j ↦ x.1.2 j), Matrix.of fun _ _ ↦ x.2)
      invFun := fun y ↦ ((fun i ↦ y.1.1 i 0, fun j ↦ y.1.2 0 j), y.2 0 0)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨W, V⟩, U⟩ ↦ Prod.ext (Prod.ext
        (by ext i j; fin_cases j; rfl) (by ext i j; fin_cases i; rfl))
        (by ext i j; fin_cases i; fin_cases j; rfl)
      map_add' := fun _ _ ↦ rfl }
  have he_cont : Continuous e := Continuous.prodMk
    (Continuous.prodMk
      (continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun _ ↦
        (continuous_apply i).comp (continuous_fst.comp continuous_fst))
      (continuous_matrixOf.mpr <| continuous_pi fun _ ↦ continuous_pi fun j ↦
        (continuous_apply j).comp (continuous_snd.comp continuous_fst)))
    (continuous_matrixOf.mpr <| continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_snd)
  have hmap := haarProb_map_addEquiv e he_cont
  let S : Set ((Matrix (Fin n) (Fin 1) ℤ_[p] × Matrix (Fin 1) (Fin n) ℤ_[p]) ×
      Matrix (Fin 1) (Fin 1) ℤ_[p]) :=
    {y | Nonempty (matrixCoker (augmentBorder M y.1.1 y.1.2 y.2) ≃+ Group0 G')}
  have hS_open : IsOpen S := by
    have hcont : Continuous (fun y :
        (Matrix (Fin n) (Fin 1) ℤ_[p] × Matrix (Fin 1) (Fin n) ℤ_[p]) ×
          Matrix (Fin 1) (Fin 1) ℤ_[p] ↦ augmentBorder M y.1.1 y.1.2 y.2) := by
      refine continuous_matrixOf.mpr <| continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simpa only [augmentBorder_castAdd_castAdd] using continuous_const
        | right j =>
          simp only [augmentBorder_castAdd_natAdd]
          exact (continuous_matrix_entry i j).comp (continuous_fst.comp continuous_fst)
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [augmentBorder_natAdd_castAdd]
          exact (continuous_matrix_entry i j).comp (continuous_snd.comp continuous_fst)
        | right j =>
          simp only [augmentBorder_natAdd_natAdd]
          exact (continuous_matrix_entry i j).comp continuous_snd
    exact (isOpen_matrixCoker_addEquiv G').preimage hcont
  have hset : {x : ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) × ℤ_[p] |
        Nonempty (matrixCoker (augmentBorder1 M x.1.1 x.1.2 x.2) ≃+ Group0 G')} =
      e ⁻¹' S := by
    ext ⟨⟨w, v⟩, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e]
    rw [augmentBorder1_eq_augmentBorder]
    rfl
  rw [hset, Measure.real_def, ← Measure.map_apply he_cont.measurable hS_open.measurableSet, hmap,
    ← Measure.real_def, haarProb_coker_augmentBorder_eq_probDelta0K hM eG G', probDelta0_apply]

end RandomMatrixRealizations

end Papers.arxiv_2408_06492
