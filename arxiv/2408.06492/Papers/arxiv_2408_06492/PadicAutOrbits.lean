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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2408_06492.PadicAutHaar
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.PadicAutCongruence
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Congruence Orbit Measures, Differential Ratios, and Haar Orbit-Stabilizer

Left and right congruence orbit Haar measures (`\label{sublemmaexpression1}`, Claims L2760 &
L2798), Jacobian differential ratios (`\label{lem:differential}`, repaired
`\label{lem:differentialk}` with $k = 2$ counterexample), and the Haar orbit-stabilizer theorem
(`\label{hlemma}`, L2372 & L2712) from Sections 2.3.4 and 2.5 of Nikita Lvov, *A Random Walk on
the Category of Finite Abelian $p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2408_06492.haarProb_rightCongruenceOrbit`
* `Papers.arxiv_2408_06492.haarProb_leftCongruenceOrbit`
* `Papers.arxiv_2408_06492.differentialkRatio`
* `Papers.arxiv_2408_06492.lem_differential`
* `Papers.arxiv_2408_06492.lem_differentialk`
* `Papers.arxiv_2408_06492.counterexample_lem_differentialk_exponent`
* `Papers.arxiv_2408_06492.haarProb_autOrbit_groupK`
* `Papers.arxiv_2408_06492.haarProb_autOrbit_groupK_one`

## Formalization Notes

* Section 2.5 (`\label{lem:differentialk}`, L2726–2731): missing exponent $k$ on
  $|H / \mathrm{im}(h)|$ in the denominator (written $|H/h|$ instead of $|H / \mathrm{im}(h)|^k$),
  witnessed by `counterexample_lem_differentialk_exponent` and repaired in `lem_differentialk`.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 3. Congruence Orbit Haar Measures and Transpose Invariance -/

section CongruenceOrbits

/-- Left congruence orbit $U_l(H) \circ h$ in $(\mathrm{GroupK}\,H)^k$. -/
def leftCongruenceOrbit {p k : ℕ} [Fact p.Prime] (H : Xk p k) (l : ℕ)
    (h : Fin k → GroupK H) : Set (Fin k → GroupK H) :=
  {g | ∃ α ∈ congruenceAutSubgroup p k H l, g = fun i ↦ α (h i)}

lemma leftCongruenceOrbit_def {p k : ℕ} [Fact p.Prime] (H : Xk p k) (l : ℕ)
    (h : Fin k → GroupK H) :
    leftCongruenceOrbit H l h =
      {g | ∃ α ∈ congruenceAutSubgroup p k H l, g = fun i ↦ α (h i)} := by rfl

@[simp, grind =]
lemma mem_leftCongruenceOrbit {p k : ℕ} [Fact p.Prime] {H : Xk p k} {l : ℕ}
    {h g : Fin k → GroupK H} :
    g ∈ leftCongruenceOrbit H l h ↔
      ∃ α ∈ congruenceAutSubgroup p k H l, g = fun i ↦ α (h i) := by rfl

/-- Right congruence orbit $h \circ U_l(\mathbb{Z}_p^k)$ in $(\mathrm{GroupK}\,H)^k$. -/
def rightCongruenceOrbit {p k : ℕ} [Fact p.Prime] (H : Xk p k) (l : ℕ)
    (h : Fin k → GroupK H) : Set (Fin k → GroupK H) :=
  {g | ∃ B : Matrix.GeneralLinearGroup (Fin k) ℤ_[p],
    Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l) B = 1 ∧
      g = fun i ↦ ∑ j : Fin k, (B j i) • h j}

lemma rightCongruenceOrbit_def {p k : ℕ} [Fact p.Prime] (H : Xk p k) (l : ℕ)
    (h : Fin k → GroupK H) :
    rightCongruenceOrbit H l h =
      {g | ∃ B : Matrix.GeneralLinearGroup (Fin k) ℤ_[p],
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l) B = 1 ∧
          g = fun i ↦ ∑ j : Fin k, (B j i) • h j} := by rfl

@[simp, grind =]
lemma mem_rightCongruenceOrbit {p k : ℕ} [Fact p.Prime] {H : Xk p k} {l : ℕ}
    {h g : Fin k → GroupK H} :
    g ∈ rightCongruenceOrbit H l h ↔
      ∃ B : Matrix.GeneralLinearGroup (Fin k) ℤ_[p],
        Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l) B = 1 ∧
          g = fun i ↦ ∑ j : Fin k, (B j i) • h j := by rfl

private noncomputable def glOfCongruenceMatrix {p k l : ℕ} [Fact p.Prime] (hl1 : 1 ≤ l)
    (C : Matrix (Fin k) (Fin k) ℤ_[p]) : Matrix.GeneralLinearGroup (Fin k) ℤ_[p] :=
  let M : Matrix (Fin k) (Fin k) ℤ_[p] := 1 + (p : ℤ_[p]) ^ l • C
  have hdet : IsUnit M.det := by
    by_contra hnu
    rw [PadicInt.not_isUnit_iff_dvd] at hnu
    have hmap : (PadicInt.toZMod (p := p)).mapMatrix M = 1 := by
      ext i j
      change PadicInt.toZMod ((1 : Matrix (Fin k) (Fin k) ℤ_[p]) i j +
        (p : ℤ_[p]) ^ l * C i j) = (1 : Matrix (Fin k) (Fin k) (ZMod p)) i j
      have hp_dvd : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ l := dvd_pow_self (p : ℤ_[p]) (by omega)
      have h0 : PadicInt.toZMod ((p : ℤ_[p]) ^ l * C i j) = 0 := by
        rw [map_mul, (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hp_dvd, zero_mul]
      rw [map_add, h0, add_zero, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    have h1 : (1 : ZMod p) = 0 := by
      calc
        (1 : ZMod p) = ((PadicInt.toZMod (p := p)).mapMatrix M).det := by rw [hmap, det_one]
        _ = PadicInt.toZMod M.det := (RingHom.map_det _ _).symm
        _ = 0 := (PadicInt.toZMod_eq_zero_iff_dvd M.det).mpr hnu
    have : Nontrivial (ZMod p) := ⟨⟨1, 0, by simp⟩⟩
    exact one_ne_zero h1
  Matrix.GeneralLinearGroup.mk'' M hdet

private lemma glOfCongruenceMatrix_val {p k l : ℕ} [Fact p.Prime] (hl1 : 1 ≤ l)
    (C : Matrix (Fin k) (Fin k) ℤ_[p]) :
    (glOfCongruenceMatrix hl1 C : Matrix (Fin k) (Fin k) ℤ_[p]) = 1 + (p : ℤ_[p]) ^ l • C :=
  rfl

private lemma glOfCongruenceMatrix_map {p k l : ℕ} [Fact p.Prime] (hl1 : 1 ≤ l)
    (C : Matrix (Fin k) (Fin k) ℤ_[p]) :
    Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := p) l)
      (glOfCongruenceMatrix hl1 C) = 1 := by
  rw [Matrix.GeneralLinearGroup.ext_iff]
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply, glOfCongruenceMatrix_val,
    Matrix.GeneralLinearGroup.coe_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, (PadicInt.toZModPow_eq_zero_iff_dvd l _).mpr dvd_rfl, zero_mul, add_zero,
    Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma exists_pow_nsmul_eq_zero_of_finite {p : ℕ} {A : Type*} [AddCommGroup A] [Finite A]
    (hA : IsAddPGroup p A) : ∃ r : ℕ, ∀ a : A, (p ^ r) • a = 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  refine ⟨∑ x : A, (hA x).choose, fun a ↦ ?_⟩
  let m := (hA a).choose
  have hm : (p ^ m) • a = 0 := (hA a).choose_spec
  have hle : m ≤ ∑ x : A, (hA x).choose :=
    Finset.single_le_sum (f := fun x ↦ (hA x).choose) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_comm, mul_nsmul, hm, smul_zero]

private lemma open_and_index_padicInt_pow_smul_top {p n : ℕ} [Fact p.Prime] (m : ℕ) :
    let U : AddSubgroup (Fin n → ℤ_[p]) :=
      ((p : ℤ_[p]) ^ m • (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p]))).toAddSubgroup
    IsOpen (U : Set (Fin n → ℤ_[p])) ∧ U.index = p ^ (m * n) := by
  intro U
  let φ : (Fin n → ℤ_[p]) →+ (Fin n → ZMod (p ^ m)) :=
    { toFun := fun v i ↦ PadicInt.toZModPow m (v i)
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp }
  have hker : U = φ.ker := by
    ext v
    change v ∈ ((p : ℤ_[p]) ^ m • (⊤ : Submodule ℤ_[p] (Fin n → ℤ_[p]))) ↔ φ v = 0
    rw [Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨w, _, rfl⟩
      ext i
      change PadicInt.toZModPow m ((p : ℤ_[p]) ^ m * w i) = 0
      rw [map_mul, (PadicInt.toZModPow_eq_zero_iff_dvd m _).mpr dvd_rfl, zero_mul]
    · intro hv
      have hdvd : ∀ i : Fin n, (p : ℤ_[p]) ^ m ∣ v i := fun i ↦
        (PadicInt.toZModPow_eq_zero_iff_dvd m _).mp (congr_fun hv i)
      choose w hw using hdvd
      exact ⟨w, Submodule.mem_top, funext fun i ↦ (hw i).symm⟩
  have hsurj : Surjective φ := fun z ↦ by
    choose a ha using fun i ↦ ZMod.intCast_surjective (z i)
    refine ⟨fun i ↦ (a i : ℤ_[p]), funext fun i ↦ ?_⟩
    change PadicInt.toZModPow m (a i : ℤ_[p]) = z i
    rw [map_intCast, ha i]
  have hset : (U : Set (Fin n → ℤ_[p])) = ⋂ i : Fin n,
      (fun v : Fin n → ℤ_[p] ↦ PadicInt.toZModPow m (v i)) ⁻¹' {0} := by
    ext v
    rw [SetLike.mem_coe, hker, AddMonoidHom.mem_ker, mem_iInter]
    exact ⟨fun hv i ↦ congr_fun hv i, fun hv ↦ funext hv⟩
  have hopen : IsOpen (U : Set (Fin n → ℤ_[p])) := by
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_discrete {0}).preimage ((PadicInt.continuous_toZModPow m).comp (continuous_apply i))
  have hind : U.index = p ^ (m * n) := by
    rw [hker, AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
      Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.card_zmod, ← pow_mul]
  exact ⟨hopen, hind⟩

private lemma index_pow_smul_submodule {p k : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] (f : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] M) (hf : Injective f) (l : ℕ) :
    ((p : ℤ_[p]) ^ l • LinearMap.range f).toAddSubgroup.index =
      p ^ (l * k) * Nat.card (M ⧸ LinearMap.range f) := by
  let L := LinearMap.range f
  let U₁ : AddSubgroup M := L.toAddSubgroup
  let U₂ : AddSubgroup M := ((p : ℤ_[p]) ^ l • L).toAddSubgroup
  have hle : U₂ ≤ U₁ := by
    rintro x ⟨y, hy, rfl⟩
    exact L.smul_mem _ hy
  have hmul := AddSubgroup.relIndex_mul_index hle
  let eL : (Fin k → ℤ_[p]) ≃ₗ[ℤ_[p]] L := LinearEquiv.ofInjective f hf
  let e : (Fin k → ℤ_[p]) ≃+ U₁ := eL.toAddEquiv
  have hcomap : (U₂.addSubgroupOf U₁).comap e.toAddMonoidHom =
      ((p : ℤ_[p]) ^ l • (⊤ : Submodule ℤ_[p] (Fin k → ℤ_[p]))).toAddSubgroup := by
    ext v
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change f v ∈ ((p : ℤ_[p]) ^ l • L) ↔
      v ∈ ((p : ℤ_[p]) ^ l • (⊤ : Submodule ℤ_[p] (Fin k → ℤ_[p])))
    rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hw⟩
      refine ⟨w, Submodule.mem_top, hf ?_⟩
      rwa [map_smul]
    · rintro ⟨w, _, rfl⟩
      exact ⟨f w, ⟨w, rfl⟩, (map_smul f _ w).symm⟩
  have hrel : U₂.relIndex U₁ = p ^ (l * k) := by
    rw [AddSubgroup.relIndex,
      ← AddSubgroup.index_comap_of_surjective (U₂.addSubgroupOf U₁)
        (f := e.toAddMonoidHom) e.surjective,
      hcomap]
    exact (open_and_index_padicInt_pow_smul_top (p := p) (n := k) l).2
  rw [← hmul, hrel]
  rfl

private def freeMat {p k : ℕ} [Fact p.Prime] {H : Xk p k} (h : Fin k → GroupK H) :
    Matrix (Fin k) (Fin k) ℤ_[p] :=
  Matrix.of fun r j ↦ (h j).2 r

private lemma freeMat_mulVec_single {p k : ℕ} [Fact p.Prime] {H : Xk p k}
    (h : Fin k → GroupK H) (j : Fin k) :
    (freeMat h).mulVec (Pi.single j 1) = (h j).2 := by
  rw [Matrix.mulVec_single_one]
  rfl

private lemma det_freeMat_ne_zero_and_card {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    (freeMat h).det ≠ 0 ∧
      Nat.card (Group0 H.tors) * Nat.card (matrixCoker (freeMat h)) =
        Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) := by
  let A := freeMat h
  let π₂ : GroupK H →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) := LinearMap.snd ℤ_[p] (Group0 H.tors) (Fin k → ℤ_[p])
  have hmap : (cokerPiSubmodule p k h).map π₂ = LinearMap.range A.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, cokerPiSubmodule_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, freeMat_mulVec_single h j⟩
    · rintro _ ⟨v, rfl⟩
      have hv : A.mulVecLin v = ∑ j : Fin k, v j • (h j).2 := by
        conv_lhs => rw [pi_eq_sum_single v, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, mulVecLin_apply, freeMat_mulVec_single]
      rw [hv]
      refine ⟨∑ j : Fin k, v j • h j,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (by rw [cokerPiSubmodule_def]; exact Submodule.subset_span ⟨j, rfl⟩), ?_⟩
      simp [π₂]
  let πbar : (GroupK H ⧸ cokerPiSubmodule p k h) →ₗ[ℤ_[p]] matrixCoker A :=
    Submodule.mapQ (cokerPiSubmodule p k h) (LinearMap.range A.mulVecLin) π₂
      (by rw [← hmap]; exact Submodule.le_comap_map _ _)
  have hπbar_surj : Surjective πbar := by
    intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk (0, v), rfl⟩
  have : Finite (matrixCoker A) := Finite.of_surjective πbar hπbar_surj
  have hA_det : A.det ≠ 0 := finite_matrixCoker_iff_det_ne_zero.mp this
  have hA_inj : Injective A.mulVecLin := injective_mulVecLin_of_det_ne_zero hA_det
  refine ⟨hA_det, ?_⟩
  let ιT : Group0 H.tors →+ πbar.toAddMonoidHom.ker :=
    { toFun := fun t ↦ ⟨Submodule.Quotient.mk (t, 0), by
        rw [AddMonoidHom.mem_ker]
        change (Submodule.Quotient.mk (0 : Fin k → ℤ_[p]) : matrixCoker A) = 0
        exact Submodule.Quotient.mk_zero _⟩
      map_zero' := Subtype.ext (by
        change (Submodule.Quotient.mk ((0 : Group0 H.tors), (0 : Fin k → ℤ_[p])) :
          GroupK H ⧸ cokerPiSubmodule p k h) = 0
        exact Submodule.Quotient.mk_zero _)
      map_add' := fun a b ↦ Subtype.ext <| by
        change Submodule.Quotient.mk (a + b, 0) =
          Submodule.Quotient.mk (a, 0) + Submodule.Quotient.mk (b, 0)
        rw [← Submodule.Quotient.mk_add]; congr 1; exact Prod.ext rfl (add_zero 0).symm }
  have hι_inj : Injective ιT := fun t₁ t₂ ht ↦ by
    have hsub : (t₁ - t₂, (0 : Fin k → ℤ_[p])) ∈ cokerPiSubmodule p k h := by
      rw [← Submodule.Quotient.mk_eq_zero, ← sub_zero (0 : Fin k → ℤ_[p])]
      change Submodule.Quotient.mk ((t₁, 0) - (t₂, 0)) =
        (0 : GroupK H ⧸ cokerPiSubmodule p k h)
      rw [Submodule.Quotient.mk_sub, sub_eq_zero]
      exact congr_arg Subtype.val ht
    rw [← range_homPadicPiLinearEquiv_symm] at hsub
    obtain ⟨c, hc⟩ := hsub
    have hc2 : ∑ j : Fin k, c j • (h j).2 = 0 := by
      simpa [Prod.snd_sum] using congr_arg Prod.snd hc
    have hc_eq : c = 0 := hA_inj <| by
      rw [map_zero]
      refine Eq.trans ?_ hc2
      conv_lhs => rw [pi_eq_sum_single c, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, mulVecLin_apply, freeMat_mulVec_single]
    have h1 := congr_arg Prod.fst hc
    rw [hc_eq] at h1
    simpa [sub_eq_zero] using h1.symm
  have hι_surj : Surjective ιT := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨t, v⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hv : v ∈ LinearMap.range A.mulVecLin := by
      change πbar (Submodule.Quotient.mk (t, v)) = 0 at hq
      change (LinearMap.range A.mulVecLin).mkQ v = 0 at hq
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨c, hc⟩ := hv
    have hc2 : ∑ j : Fin k, c j • (h j).2 = v := by
      rw [← hc]
      conv_rhs => rw [pi_eq_sum_single c, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, mulVecLin_apply, freeMat_mulVec_single]
    refine ⟨t - ∑ j : Fin k, c j • (h j).1, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (t - ∑ j : Fin k, c j • (h j).1, 0) =
      Submodule.Quotient.mk (t, v)
    rw [eq_comm, Submodule.Quotient.eq, ← range_homPadicPiLinearEquiv_symm]
    refine ⟨c, Prod.ext ?_ ?_⟩
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using hc2
  let eKer : Group0 H.tors ≃+ πbar.toAddMonoidHom.ker := AddEquiv.ofBijective ιT ⟨hι_inj, hι_surj⟩
  have hlag := AddSubgroup.card_mul_index πbar.toAddMonoidHom.ker
  rw [AddSubgroup.index, Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective πbar.toAddMonoidHom hπbar_surj).toEquiv,
    ← Nat.card_congr eKer.toEquiv] at hlag
  exact hlag

/-- Claim (L2760): For $l \ge 1$ and $h \in (\mathrm{GroupK}\,H)^k$ with finite cokernel,
the Haar probability of the right congruence orbit $h \circ U_l(\mathbb{Z}_p^k)$ is
$|H / \mathrm{im}(h)|^{-k} p^{-lk^2}$. -/
theorem haarProb_rightCongruenceOrbit {p k l : ℕ} [Fact p.Prime] (H : Xk p k) (hl1 : 1 ≤ l)
    {h : Fin k → GroupK H} (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    (haarProb (Fin k → GroupK H)).real (rightCongruenceOrbit H l h) =
      ((Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) : ℝ) ^ k * ((p : ℝ) ^ l) ^ (k ^ 2))⁻¹ := by
  have hQ_p : IsAddPGroup p (GroupK H ⧸ cokerPiSubmodule p k h) :=
    (injective_of_finite_quotient_cokerPiSubmodule H h hFin).2
  have hinj : Injective ((homPadicPiLinearEquiv p k (GroupK H)).symm h) :=
    (injective_of_finite_quotient_cokerPiSubmodule H h hFin).1
  obtain ⟨r, hr⟩ := exists_pow_nsmul_eq_zero_of_finite hQ_p
  let L₁ : Submodule ℤ_[p] (GroupK H) := (p : ℤ_[p]) ^ l • cokerPiSubmodule p k h
  have hL₁_open : IsOpen (L₁.toAddSubgroup : Set (GroupK H)) := by
    let U₀ : Set (GroupK H) := ({0} : Set (Group0 H.tors)) ×ˢ
      (((p : ℤ_[p]) ^ (l + r) • (⊤ : Submodule ℤ_[p] (Fin k → ℤ_[p])) :
        Submodule ℤ_[p] (Fin k → ℤ_[p])) : Set (Fin k → ℤ_[p]))
    have hU₀_open : IsOpen U₀ :=
      (isOpen_discrete _).prod (open_and_index_padicInt_pow_smul_top (p := p) (n := k) (l + r)).1
    have hU₀_sub : U₀ ⊆ (L₁.toAddSubgroup : Set (GroupK H)) := by
      rintro ⟨t, v⟩ ⟨ht, hv⟩
      rw [mem_singleton_iff] at ht
      subst ht
      obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
      have hw_mem : (p : ℤ_[p]) ^ r • (0, w) ∈ cokerPiSubmodule p k h := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
          Submodule.Quotient.mk_smul, hr]
      have hprod : ((0 : Group0 H.tors), (p : ℤ_[p]) ^ (l + r) • w) =
          (p : ℤ_[p]) ^ l • ((p : ℤ_[p]) ^ r • ((0 : Group0 H.tors), w)) := by
        refine Prod.ext (by simp) ?_
        change ((p : ℤ_[p]) ^ (l + r)) • w = ((p : ℤ_[p]) ^ l) • (((p : ℤ_[p]) ^ r) • w)
        rw [pow_add, mul_smul]
      rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, hprod]
      exact Submodule.smul_mem_pointwise_smul _ _ _ hw_mem
    refine AddSubgroup.isOpen_of_mem_nhds L₁.toAddSubgroup (g := 0) ?_
    exact mem_nhds_iff.mpr ⟨U₀, hU₀_sub, hU₀_open, ⟨rfl, Submodule.zero_mem _⟩⟩
  let U : AddSubgroup (Fin k → GroupK H) := (Submodule.pi Set.univ fun _ : Fin k ↦ L₁).toAddSubgroup
  have hU_open : IsOpen (U : Set (Fin k → GroupK H)) := by
    have hset : (U : Set (Fin k → GroupK H)) =
        Set.pi Set.univ fun _ : Fin k ↦ (L₁.toAddSubgroup : Set (GroupK H)) := rfl
    rw [hset]
    exact isOpen_set_pi finite_univ fun _ _ ↦ hL₁_open
  have hcoset : rightCongruenceOrbit H l h = (h + ·) '' (U : Set (Fin k → GroupK H)) := by
    ext g
    rw [mem_rightCongruenceOrbit, mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨(fun i ↦ ∑ j : Fin k, (B j i) • h j) - h, ?_, add_sub_cancel _ _⟩
      intro i _
      have hdvd : ∀ j : Fin k, (p : ℤ_[p]) ^ l ∣ (B j i - (1 : Matrix (Fin k) (Fin k) ℤ_[p]) j i) :=
        fun j ↦ dvd_sub_one_of_map_eq_one hB j i
      choose c hc using hdvd
      have hdiff : (∑ j : Fin k, (B j i) • h j) - h i =
          (p : ℤ_[p]) ^ l • ∑ j : Fin k, c j • h j := by
        have h1 : h i = ∑ j : Fin k, ((1 : Matrix (Fin k) (Fin k) ℤ_[p]) j i) • h j := by
          simp [Matrix.one_apply, ite_smul]
        rw [h1, ← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← sub_smul, hc j, mul_smul]
      rw [Pi.sub_apply, hdiff]
      refine Submodule.smul_mem_pointwise_smul _ _ _
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (by rw [cokerPiSubmodule_def]; exact Submodule.subset_span ⟨j, rfl⟩))
    · rintro ⟨d, hd, rfl⟩
      have hex : ∀ i : Fin k, ∃ c : Fin k → ℤ_[p],
          (p : ℤ_[p]) ^ l • ∑ j : Fin k, c j • h j = d i := fun i ↦ by
        obtain ⟨y, hy, hyi⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hd i trivial)
        rw [← range_homPadicPiLinearEquiv_symm] at hy
        obtain ⟨c, rfl⟩ := hy
        rw [homPadicPiLinearEquiv_symm_apply] at hyi
        exact ⟨c, hyi⟩
      choose C hC using hex
      let Cmat : Matrix (Fin k) (Fin k) ℤ_[p] := Matrix.of fun j i ↦ C i j
      refine ⟨glOfCongruenceMatrix hl1 Cmat, glOfCongruenceMatrix_map hl1 Cmat, funext fun i ↦ ?_⟩
      change h i + d i = ∑ j : Fin k,
        ((1 : Matrix (Fin k) (Fin k) ℤ_[p]) j i + (p : ℤ_[p]) ^ l * Cmat j i) • h j
      simp_rw [add_smul, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin k, ((1 : Matrix (Fin k) (Fin k) ℤ_[p]) j i) • h j = h i := by
        simp [Matrix.one_apply, ite_smul]
      have h2 : ∑ j : Fin k, ((p : ℤ_[p]) ^ l * Cmat j i) • h j = d i := by
        rw [← hC i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul]; rfl
      rw [h1, h2]
  have hindU : U.index =
      (Nat.card (GroupK H ⧸ cokerPiSubmodule p k h)) ^ k * (p ^ l) ^ (k ^ 2) := by
    let ψ : (Fin k → GroupK H) →+ (Fin k → (GroupK H ⧸ L₁)) :=
      { toFun := fun x i ↦ Submodule.Quotient.mk (x i)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp }
    have hψ_surj : Surjective ψ := fun q ↦ by
      choose x hx using fun i ↦ Submodule.Quotient.mk_surjective L₁ (q i)
      exact ⟨x, funext hx⟩
    have hker : U = ψ.ker := by
      ext x
      rw [AddMonoidHom.mem_ker]
      change (∀ i ∈ Set.univ, x i ∈ L₁) ↔ (fun i ↦ Submodule.Quotient.mk (x i)) = 0
      simp [funext_iff, Submodule.Quotient.mk_eq_zero]
    have hL₁_ind : Nat.card (GroupK H ⧸ L₁) =
        p ^ (l * k) * Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) := by
      have h := index_pow_smul_submodule ((homPadicPiLinearEquiv p k (GroupK H)).symm h) hinj l
      rwa [range_homPadicPiLinearEquiv_symm] at h
    rw [hker, AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      Nat.card_pi, Finset.prod_const, Finset.card_fin, hL₁_ind, mul_pow, mul_comm,
      ← pow_mul, ← pow_mul, show l * k * k = l * k ^ 2 by ring]
  rw [hcoset, haarProb_real_coset_of_isOpen hU_open h, hindU, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_pow]

private lemma leftCongruenceOrbit_coset {p k l : ℕ} [Fact p.Prime] (H : Xk p k) (hl1 : 1 ≤ l)
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) {h : Fin k → GroupK H}
    (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    ∃ U : AddSubgroup (Fin k → GroupK H),
      IsOpen (U : Set (Fin k → GroupK H)) ∧
        leftCongruenceOrbit H l h = (h + ·) '' (U : Set (Fin k → GroupK H)) ∧
        U.index = (Nat.card (GroupK H ⧸ cokerPiSubmodule p k h)) ^ k * (p ^ l) ^ (k ^ 2) := by
  let A := freeMat h
  obtain ⟨hA_det, hcard_prod⟩ := det_freeMat_ne_zero_and_card H h hFin
  have hAT_det : A.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hAT_inj : Injective A.transpose.mulVecLin := injective_mulVecLin_of_det_ne_zero hAT_det
  let eProd : (Fin k → GroupK H) ≃+ ((Fin k → Group0 H.tors) × (Fin k → Fin k → ℤ_[p])) :=
    { toFun := fun g ↦ (fun i ↦ (g i).1, fun r i ↦ (g i).2 r)
      invFun := fun p i ↦ (p.1 i, fun r ↦ p.2 r i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have heProd_cont : Continuous eProd :=
    Continuous.prodMk (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i))
      (continuous_pi fun r ↦ continuous_pi fun i ↦
        (continuous_apply r).comp (continuous_snd.comp (continuous_apply i)))
  let L_mat : Submodule ℤ_[p] (Fin k → ℤ_[p]) :=
    (p : ℤ_[p]) ^ l • LinearMap.range A.transpose.mulVecLin
  have hL_mat_open : IsOpen (L_mat.toAddSubgroup : Set (Fin k → ℤ_[p])) := by
    have : Finite (matrixCoker A.transpose) := finite_matrixCoker_iff_det_ne_zero.mpr hAT_det
    obtain ⟨r, hr⟩ := exists_pow_nsmul_eq_zero_of_finite
      (isAddPGroup_matrixCoker_of_det_ne_zero hAT_det)
    let U₀ : Set (Fin k → ℤ_[p]) :=
      (((p : ℤ_[p]) ^ (l + r) • (⊤ : Submodule ℤ_[p] (Fin k → ℤ_[p])) :
        Submodule ℤ_[p] (Fin k → ℤ_[p])) : Set (Fin k → ℤ_[p]))
    have hU₀_open : IsOpen U₀ := (open_and_index_padicInt_pow_smul_top (p := p) (n := k) (l + r)).1
    have hU₀_sub : U₀ ⊆ (L_mat.toAddSubgroup : Set (Fin k → ℤ_[p])) := by
      rintro v hv
      obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
      have hw_mem : (p : ℤ_[p]) ^ r • w ∈ LinearMap.range A.transpose.mulVecLin := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
          Submodule.Quotient.mk_smul, hr]
      have hpow : (p : ℤ_[p]) ^ (l + r) • w = (p : ℤ_[p]) ^ l • ((p : ℤ_[p]) ^ r • w) := by
        rw [pow_add, mul_smul]
      rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, hpow]
      exact Submodule.smul_mem_pointwise_smul _ _ _ hw_mem
    refine AddSubgroup.isOpen_of_mem_nhds L_mat.toAddSubgroup (g := 0) ?_
    exact mem_nhds_iff.mpr ⟨U₀, hU₀_sub, hU₀_open, Submodule.zero_mem _⟩
  let M_sub : AddSubgroup (Fin k → Fin k → ℤ_[p]) :=
    (Submodule.pi Set.univ fun _ : Fin k ↦ L_mat).toAddSubgroup
  have hM_open : IsOpen (M_sub : Set (Fin k → Fin k → ℤ_[p])) := by
    have hset : (M_sub : Set (Fin k → Fin k → ℤ_[p])) =
        Set.pi Set.univ fun _ : Fin k ↦ (L_mat.toAddSubgroup : Set (Fin k → ℤ_[p])) := rfl
    rw [hset]
    exact isOpen_set_pi finite_univ fun _ _ ↦ hL_mat_open
  let P_sub : AddSubgroup ((Fin k → Group0 H.tors) × (Fin k → Fin k → ℤ_[p])) :=
    (⊥ : AddSubgroup (Fin k → Group0 H.tors)).prod M_sub
  let U : AddSubgroup (Fin k → GroupK H) := P_sub.comap eProd.toAddMonoidHom
  have hU_open : IsOpen (U : Set (Fin k → GroupK H)) :=
    ((isOpen_discrete _).prod hM_open).preimage heProd_cont
  have hcoset : leftCongruenceOrbit H l h = (h + ·) '' (U : Set (Fin k → GroupK H)) := by
    ext g
    rw [mem_leftCongruenceOrbit, mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨(fun i ↦ α (h i)) - h, ?_, add_sub_cancel _ _⟩
      obtain ⟨hT, htau, hGL⟩ := (mem_congruenceAutSubgroup_iff_coords hl α).mp hα
      let B := autFreeMatrixOfAutGroupK H α
      have hdvd : ∀ r s : Fin k,
          (p : ℤ_[p]) ^ l ∣ ((B : Matrix (Fin k) (Fin k) ℤ_[p]) r s -
            (1 : Matrix (Fin k) (Fin k) ℤ_[p]) r s) := dvd_sub_one_of_map_eq_one hGL
      choose C hC using hdvd
      have hα_apply : ∀ x : GroupK H,
          α x = (x.1, (B : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec x.2) :=
        apply_of_coords_eq H α hT htau
      refine ⟨funext fun i ↦ ?_, fun r _ ↦ ?_⟩
      · change ((α (h i) - h i).1) = 0
        rw [Prod.fst_sub, hα_apply (h i), sub_self]
      · refine ⟨A.transpose.mulVec (fun s ↦ C r s), ⟨fun s ↦ C r s, rfl⟩, funext fun i ↦ ?_⟩
        change (p : ℤ_[p]) ^ l * A.transpose.mulVec (fun s ↦ C r s) i = (α (h i)).2 r - (h i).2 r
        rw [hα_apply (h i)]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        dsimp only [A, freeMat, Matrix.of_apply]
        have h1 : (h i).2 r = ∑ s : Fin k, (1 : Matrix (Fin k) (Fin k) ℤ_[p]) r s * (h i).2 s := by
          simp [Matrix.one_apply]
        conv_rhs => rw [h1, ← Finset.sum_sub_distrib]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← sub_mul, hC r s]
        ring
    · rintro ⟨d, hd, rfl⟩
      have hd1 : ∀ i : Fin k, (d i).1 = 0 := fun i ↦ congr_fun hd.1 i
      have hd2 : ∀ r : Fin k, ∃ row : Fin k → ℤ_[p],
          (p : ℤ_[p]) ^ l • A.transpose.mulVec row = fun i ↦ (d i).2 r := fun r ↦ by
        obtain ⟨y, ⟨row, hy⟩, hyr⟩ :=
          (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hd.2 r trivial)
        exact ⟨row, by
          change (p : ℤ_[p]) ^ l • A.transpose.mulVec row = (eProd.toAddMonoidHom d).2 r
          rw [← hyr, ← hy]; rfl⟩
      choose C hC using hd2
      let Cmat : Matrix (Fin k) (Fin k) ℤ_[p] := Matrix.of fun r s ↦ C r s
      let B := glOfCongruenceMatrix hl1 Cmat
      let α := buildAutGroupK H (AddEquiv.refl _) 0 B
      have hα_mem : α ∈ congruenceAutSubgroup p k H l := by
        rw [mem_congruenceAutSubgroup_iff_coords hl]
        exact ⟨autTors_buildAutGroupK H (AddEquiv.refl _) 0 B,
          fun i ↦ autTau_buildAutGroupK H (AddEquiv.refl _) 0 B i,
          by rw [autFreeMatrix_buildAutGroupK]; exact glOfCongruenceMatrix_map hl1 Cmat⟩
      refine ⟨α, hα_mem, funext fun i ↦ Prod.ext ?_ (funext fun r ↦ ?_)⟩
      · change (h i).1 + (d i).1 = (buildAutGroupK H (AddEquiv.refl _) 0 B (h i)).1
        rw [hd1 i, add_zero, buildAutGroupK_apply]; simp
      · change (h i).2 r + (d i).2 r = (buildAutGroupK H (AddEquiv.refl _) 0 B (h i)).2 r
        have hdr : (d i).2 r = (p : ℤ_[p]) ^ l * ∑ s : Fin k, C r s * (h i).2 s := by
          have hci := congr_fun (hC r) i
          rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hci
          simp only [Matrix.transpose_apply] at hci
          dsimp only [A, freeMat, Matrix.of_apply] at hci
          rw [← hci]
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
        have hB : (buildAutGroupK H (AddEquiv.refl _) 0 B (h i)).2 r =
            (h i).2 r + (p : ℤ_[p]) ^ l * ∑ s : Fin k, C r s * (h i).2 s := by
          rw [buildAutGroupK_apply, glOfCongruenceMatrix_val]
          simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Cmat, Matrix.of_apply]; ring
        rw [hdr, hB]
  have hindU : U.index =
      (Nat.card (GroupK H ⧸ cokerPiSubmodule p k h)) ^ k * (p ^ l) ^ (k ^ 2) := by
    let ψ₂ : ((Fin k → Group0 H.tors) × (Fin k → Fin k → ℤ_[p])) →+
        ((Fin k → Group0 H.tors) × (Fin k → ((Fin k → ℤ_[p]) ⧸ L_mat))) :=
      { toFun := fun q ↦ (q.1, fun r ↦ Submodule.Quotient.mk (q.2 r))
        map_zero' := by ext <;> simp
        map_add' := fun x y ↦ by ext <;> simp }
    have hψ₂_surj : Surjective ψ₂ := fun ⟨t, q⟩ ↦ by
      choose x hx using fun r ↦ Submodule.Quotient.mk_surjective L_mat (q r)
      exact ⟨(t, x), Prod.ext rfl (funext hx)⟩
    have hP_ker : P_sub = ψ₂.ker := by
      ext ⟨t, X⟩
      rw [AddMonoidHom.mem_ker, Prod.ext_iff]
      change (t ∈ (⊥ : AddSubgroup _) ∧ ∀ r ∈ Set.univ, X r ∈ L_mat) ↔
        t = 0 ∧ (fun r ↦ Submodule.Quotient.mk (X r)) = 0
      simp [funext_iff, Submodule.Quotient.mk_eq_zero]
    have hL_ind : Nat.card ((Fin k → ℤ_[p]) ⧸ L_mat) =
        p ^ (l * k) * Nat.card (matrixCoker A.transpose) :=
      index_pow_smul_submodule A.transpose.mulVecLin hAT_inj l
    have hP_ind : P_sub.index =
        (Nat.card (Group0 H.tors)) ^ k *
          (p ^ (l * k) * Nat.card (matrixCoker A.transpose)) ^ k := by
      rw [hP_ker, AddSubgroup.index,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ₂ hψ₂_surj).toEquiv,
        Nat.card_prod, Nat.card_pi, Nat.card_pi, Finset.prod_const, Finset.prod_const,
        Finset.card_fin, hL_ind]
    rw [AddSubgroup.index_comap_of_surjective _ eProd.surjective, hP_ind,
      natCard_matrixCoker_transpose hA_det, mul_pow, mul_comm ((p ^ (l * k)) ^ k),
      ← mul_assoc, ← mul_pow, hcard_prod, ← pow_mul, ← pow_mul, show l * k * k = l * k ^ 2 by ring]
  exact ⟨U, hU_open, hcoset, hindU⟩

/-- Claim (L2798) and Lemma (`\label{sublemmaexpression1}`, L2754): For $l \ge 1$ such that
$p^l$ annihilates $H_{\mathrm{tors}}$ and $h \in (\mathrm{GroupK}\,H)^k$ with finite cokernel,
the Haar probability of the left congruence orbit $U_l(H) \circ h$ equals
$|H / \mathrm{im}(h)|^{-k} p^{-lk^2}$. -/
theorem haarProb_leftCongruenceOrbit {p k l : ℕ} [Fact p.Prime] (H : Xk p k) (hl1 : 1 ≤ l)
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) {h : Fin k → GroupK H}
    (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    (haarProb (Fin k → GroupK H)).real (leftCongruenceOrbit H l h) =
      ((Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) : ℝ) ^ k * ((p : ℝ) ^ l) ^ (k ^ 2))⁻¹ := by
  obtain ⟨U, hU_open, hcoset, hindU⟩ := leftCongruenceOrbit_coset H hl1 hl hFin
  rw [hcoset, haarProb_real_coset_of_isOpen hU_open h, hindU, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_pow]

end CongruenceOrbits

/-! ### 4. Differential Jacobian Ratio and Erratum Witness -/

section DifferentialRatio

/-- Differential Jacobian ratio
$\nu(U_l(H) \circ h) \cdot |\mathrm{Aut}(H) / U_l(H)|$ on $\mathrm{GroupK}\,H$. -/
noncomputable def differentialkRatio (p k : ℕ) [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) (l : ℕ) : ℝ :=
  (haarProb (Fin k → GroupK H)).real (leftCongruenceOrbit H l h) *
    ((congruenceAutSubgroup p k H l).index : ℝ)

lemma differentialkRatio_def (p k : ℕ) [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) (l : ℕ) :
    differentialkRatio p k H h l =
      (haarProb (Fin k → GroupK H)).real (leftCongruenceOrbit H l h) *
        ((congruenceAutSubgroup p k H l).index : ℝ) := by rfl

/-- Repaired Lemma (`\label{lem:differentialk}`, L2726–2731): For $l \ge 1$ such that $p^l$
annihilates $H_{\mathrm{tors}}$ and $h \in (\mathrm{GroupK}\,H)^k$ with finite cokernel,
`differentialkRatio p k H h l` equals
$\frac{c_0}{c_k} \frac{|\mathrm{Aut}(H_{\mathrm{tors}})| |H_{\mathrm{tors}}|^k}
{|H / \mathrm{im}(h)|^k}$, repairing the missing exponent $k$ on $|H / \mathrm{im}(h)|$ in
the source. -/
theorem lem_differentialk {p k l : ℕ} [Fact p.Prime] (H : Xk p k) (hl1 : 1 ≤ l)
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) {h : Fin k → GroupK H}
    (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    differentialkRatio p k H h l =
      (c0 p / ck p k) * (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ) *
        (Nat.card (Group0 H.tors) : ℝ) ^ k /
        (Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) : ℝ) ^ k := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcQ : (Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [differentialkRatio_def, haarProb_leftCongruenceOrbit H hl1 hl hFin,
    index_congruenceAutSubgroup H hl1 hl, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    ← card_GL_zmod_pow_div (p := p) (k := k) hl1, ← pow_mul (p : ℝ) l (k ^ 2)]
  field_simp [hp0, hcQ]

/-- Rank-$1$ Lemma (`\label{lem:differential}`, L2416–2421): Specialization of
`lem_differentialk` to $k = 1$, where $c_0 / c_1 = (p - 1) / p$. -/
theorem lem_differential {p l : ℕ} [Fact p.Prime] (H : Xk p 1) (hl1 : 1 ≤ l)
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) {h : Fin 1 → GroupK H}
    (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p 1 h)) :
    differentialkRatio p 1 H h l =
      (((p : ℝ) - 1) / p) * (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ) *
        (Nat.card (Group0 H.tors) : ℝ) /
        (Nat.card (GroupK H ⧸ cokerPiSubmodule p 1 h) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hck : c0 p / ck p 1 = ((p : ℝ) - 1) / p := by
    rw [c1_eq hp]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
    have hc0 : c0 p ≠ 0 := (c0_pos hp).ne'
    field_simp
  rw [lem_differentialk H hl1 hl hFin, hck, pow_one, pow_one]

/-- Erratum witness for `\label{lem:differentialk}` (L2726–2731): for every prime $p$, taking
$k = 2$, $H = \langle \mathrm{default} \rangle$ (trivial torsion), $h_i = (0, p e_i)$, and
$l = 1$, the true differential ratio is $(c_0 / c_2) / p^4$, strictly smaller than the source's
unexponentiated formula $(c_0 / c_2) / p^2$. -/
theorem counterexample_lem_differentialk_exponent (p : ℕ) [Fact p.Prime] :
    ∃ (H : Xk p 2) (h : Fin 2 → GroupK H) (l : ℕ),
      1 ≤ l ∧ (∀ g : Group0 H.tors, (p ^ l) • g = 0) ∧
        Finite (GroupK H ⧸ cokerPiSubmodule p 2 h) ∧
        differentialkRatio p 2 H h l <
          (c0 p / ck p 2) * (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ) *
            (Nat.card (Group0 H.tors) : ℝ) ^ 2 /
            (Nat.card (GroupK H ⧸ cokerPiSubmodule p 2 h) : ℝ) := by
  have hp : p.Prime := Fact.out
  let H : Xk p 2 := ⟨default⟩
  let h : Fin 2 → GroupK H := fun i ↦ (0, (p : ℤ_[p]) • Pi.single i 1)
  have hcardT : Nat.card (Group0 H.tors) = 1 := by rw [natCard_group0 hp H.tors]; rfl
  have hsubT : Subsingleton (Group0 H.tors) := (Nat.card_eq_one_iff_unique.mp hcardT).1
  have hl : ∀ g : Group0 H.tors, (p ^ 1) • g = 0 := fun g ↦ by
    rw [Subsingleton.elim g 0, smul_zero]
  have hcardAut : Nat.card (Group0 H.tors ≃+ Group0 H.tors) = 1 := by
    have : Unique (Group0 H.tors ≃+ Group0 H.tors) :=
      ⟨⟨AddEquiv.refl _⟩, fun _ ↦ AddEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact Nat.card_unique
  let ψ : GroupK H →+ (Fin 2 → ZMod p) :=
    { toFun := fun x i ↦ PadicInt.toZMod (x.2 i)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hψ_surj : Surjective ψ := fun z ↦ by
    choose a ha using fun i ↦ ZMod.intCast_surjective (z i)
    refine ⟨(0, fun i ↦ (a i : ℤ_[p])), funext fun i ↦ ?_⟩
    change PadicInt.toZMod (a i : ℤ_[p]) = z i
    rw [map_intCast, ha i]
  have hker : (cokerPiSubmodule p 2 h).toAddSubgroup = ψ.ker := by
    ext x
    rw [Submodule.mem_toAddSubgroup, ← range_homPadicPiLinearEquiv_symm, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨c, rfl⟩
      refine funext fun i ↦ ?_
      change PadicInt.toZMod (((homPadicPiLinearEquiv p 2 (GroupK H)).symm h c).2 i) = 0
      rw [homPadicPiLinearEquiv_symm_apply, Prod.snd_sum, Finset.sum_apply]
      simp_rw [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [(PadicInt.toZMod_eq_zero_iff_dvd _).mpr]
      exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · intro hx
      have hdvd : ∀ i : Fin 2, (p : ℤ_[p]) ∣ x.2 i := fun i ↦
        (PadicInt.toZMod_eq_zero_iff_dvd _).mp (congr_fun hx i)
      choose c hc using hdvd
      refine ⟨c, Prod.ext (Subsingleton.elim _ _) (funext fun i ↦ ?_)⟩
      rw [homPadicPiLinearEquiv_symm_apply, Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [h, Pi.single_eq_of_ne hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simpa [h, mul_comm] using (hc i).symm
  let eQ : (GroupK H ⧸ cokerPiSubmodule p 2 h) ≃+ (Fin 2 → ZMod p) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hFin : Finite (GroupK H ⧸ cokerPiSubmodule p 2 h) := Finite.of_equiv _ eQ.symm.toEquiv
  have hcardQ : Nat.card (GroupK H ⧸ cokerPiSubmodule p 2 h) = p ^ 2 := by
    rw [Nat.card_congr eQ.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_fin, Nat.card_zmod]
  refine ⟨H, h, 1, le_rfl, hl, hFin, ?_⟩
  rw [lem_differentialk H le_rfl hl hFin, hcardT, hcardAut, hcardQ]
  simp only [Nat.cast_one, one_pow, mul_one, Nat.cast_pow]
  have hpos : 0 < c0 p / ck p 2 := div_pos (c0_pos hp) (ck_pos hp 2)
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hlt : (p : ℝ) ^ 2 < ((p : ℝ) ^ 2) ^ 2 := by
    have hp2 : (1 : ℝ) < (p : ℝ) ^ 2 := one_lt_pow₀ hp1 (by norm_num)
    simpa [sq] using lt_mul_of_one_lt_right (by positivity) hp2
  exact div_lt_div_of_pos_left hpos (by positivity) hlt

end DifferentialRatio

/-! ### 5. Haar Orbit-Stabilizer Theorem -/

section HaarOrbitStabilizer

private lemma continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mem_autFixInj_cokerPi {p k : ℕ} [Fact p.Prime] {H : Xk p k}
    {h : Fin k → GroupK H} (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h))
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) :
    α ∈ AutFixInj (cokerPiShortExact H h hFin) ↔ ∀ i : Fin k, α (h i) = h i := by
  rw [mem_autFixInj]
  have hpi : ∀ j : Fin k, (cokerPiShortExact H h hFin).inj (Pi.single j 1) = h j := fun j ↦ by
    rw [cokerPiShortExact_inj, homPadicPiLinearEquiv_symm_apply, Finset.sum_eq_single j
      (fun i _ hji ↦ by rw [Pi.single_eq_of_ne hji, zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same, one_smul]
  refine ⟨fun hα j ↦ ?_, fun hα ↦ LinearMap.ext fun v ↦ ?_⟩
  · have h1 : α ((cokerPiShortExact H h hFin).inj (Pi.single j 1)) =
        (cokerPiShortExact H h hFin).inj (Pi.single j 1) :=
      LinearMap.congr_fun hα (Pi.single j 1)
    rwa [hpi j] at h1
  · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cokerPiShortExact_inj,
      homPadicPiLinearEquiv_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hα i]

private lemma continuous_linearEquiv_groupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) : Continuous α := by
  have hsmul : ∀ t : Group0 H.tors, Continuous (fun c : ℤ_[p] ↦ c • t) := fun t ↦ by
    rw [continuous_discrete_rng]
    intro a
    refine isOpen_iff_forall_mem_open.mpr fun c hc ↦ ?_
    obtain ⟨m, hm⟩ := exists_pow_nsmul_eq_zero_group0 H.tors
    refine ⟨(PadicInt.toZModPow (p := p) m) ⁻¹' {PadicInt.toZModPow (p := p) m c},
      fun c' hc' ↦ ?_,
      (PadicInt.continuous_toZModPow m).isOpen_preimage _ (isOpen_discrete _), rfl⟩
    obtain ⟨q, hq⟩ := (PadicInt.toZModPow_eq_iff_dvd_sub m).mp hc'.symm
    have h0 : (c' - c) • t = 0 := by
      rw [hq, mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hm t, smul_zero]
    rw [sub_smul, sub_eq_zero] at h0
    exact h0.trans hc
  have hfun : (α : GroupK H → GroupK H) = fun x : GroupK H ↦
      ((padicLinearEquivEquivAddEquiv (isAddPGroup_group0 H.tors)).symm
          (autTorsOfAutGroupK H α) x.1 +
          ∑ i : Fin k, x.2 i • (α (0, Pi.single i 1)).1,
        (autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]).mulVec x.2) := by
    funext ⟨g, v⟩
    exact (LinearEquiv.congr_fun (eq_buildAutGroupK H α) (g, v)).trans
      (buildAutGroupK_apply H _ _ _ (g, v))
  rw [hfun]
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.add (continuous_of_discreteTopology.comp continuous_fst) ?_
    exact continuous_finset_sum' Finset.univ fun i _ ↦
      (hsmul _).comp ((continuous_apply i).comp continuous_snd)
  · refine continuous_pi fun r ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finset_sum' Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)

private lemma congruenceAutSubgroup_inf_autFixInj_eq_bot {p k l : ℕ} [Fact p.Prime] (H : Xk p k)
    (hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0) {h : Fin k → GroupK H}
    (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    congruenceAutSubgroup p k H l ⊓ AutFixInj (cokerPiShortExact H h hFin) = ⊥ := by
  rw [eq_bot_iff]
  rintro α ⟨hU, hS⟩
  rw [Subgroup.mem_bot]
  obtain ⟨hT, htau, _⟩ := (mem_congruenceAutSubgroup_iff_coords hl α).mp hU
  have hA_det : (freeMat h).det ≠ 0 := (det_freeMat_ne_zero_and_card H h hFin).1
  let B : Matrix (Fin k) (Fin k) ℤ_[p] := autFreeMatrixOfAutGroupK H α
  have hfix : ∀ j : Fin k, B.mulVec ((freeMat h).mulVec (Pi.single j 1)) =
      (freeMat h).mulVec (Pi.single j 1) := fun j ↦ by
    rw [freeMat_mulVec_single]
    have hj := congr_arg Prod.snd ((mem_autFixInj_cokerPi hFin α).mp hS j)
    rw [apply_of_coords_eq H α hT htau (h j)] at hj
    exact hj
  have hmul : (B - 1) * freeMat h = 0 := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hfix j, sub_self, zero_mulVec]
  have hB1 : B = 1 := by
    have hadj : (freeMat h).det • (B - 1) = 0 := by
      calc (freeMat h).det • (B - 1)
          = (B - 1) * ((freeMat h).det • (1 : Matrix (Fin k) (Fin k) ℤ_[p])) := by
            rw [mul_smul_comm, mul_one]
        _ = (B - 1) * (freeMat h * (freeMat h).adjugate) := by rw [Matrix.mul_adjugate]
        _ = ((B - 1) * freeMat h) * (freeMat h).adjugate := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [hmul, zero_mul]
    refine Matrix.ext fun r s ↦ ?_
    have h0 : (freeMat h).det * (B r s - (1 : Matrix (Fin k) (Fin k) ℤ_[p]) r s) = 0 :=
      congr_fun (congr_fun hadj r) s
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hA_det)
  exact LinearEquiv.ext fun x ↦ by
    rw [apply_of_coords_eq H α hT htau x]
    change (x.1, B.mulVec x.2) = x
    rw [hB1, one_mulVec]

/-- Haar Orbit-Stabilizer Theorem (`\label{hlemma}`, L2712 / L2897): For $H \in X_k$ and
$h \in (\mathrm{GroupK}\,H)^k$ with finite cokernel,
$\nu(\mathrm{Aut}(H) \circ h) = \frac{c_0}{c_k}
\frac{|\mathrm{Aut}(H_{\mathrm{tors}})| |H_{\mathrm{tors}}|^k}
{|\mathrm{Aut}(H, h)| |H / \mathrm{im}(h)|^k}$. -/
theorem haarProb_autOrbit_groupK {p k : ℕ} [Fact p.Prime] (H : Xk p k) {h : Fin k → GroupK H}
    (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    (haarProb (Fin k → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      (c0 p / ck p k) * (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ) *
        (Nat.card (Group0 H.tors) : ℝ) ^ k /
        ((Nat.card (AutFixInj (cokerPiShortExact H h hFin)) : ℝ) *
          (Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) : ℝ) ^ k) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨l₀, hl₀⟩ := exists_pow_nsmul_eq_zero_group0 H.tors
  let l := l₀ + 1
  have hl1 : 1 ≤ l := Nat.le_add_left 1 l₀
  have hl : ∀ g : Group0 H.tors, (p ^ l) • g = 0 := fun g ↦ by
    rw [pow_succ, mul_nsmul, hl₀ g, smul_zero]
  let AutH := GroupK H ≃ₗ[ℤ_[p]] GroupK H
  let U : Subgroup AutH := congruenceAutSubgroup p k H l
  have hU_norm : U.Normal := instNormalCongruenceAutSubgroup p k H l
  let S : Subgroup AutH := AutFixInj (cokerPiShortExact H h hFin)
  let K : Subgroup AutH := U ⊔ S
  have hinf : U ⊓ S = ⊥ := congruenceAutSubgroup_inf_autFixInj_eq_bot H hl hFin
  have hrel : U.relIndex K = Nat.card S := by
    have hsub : U.subgroupOf S = ⊥ := Subgroup.subgroupOf_eq_bot.mpr (disjoint_iff.mpr hinf)
    rw [Subgroup.relIndex_sup_left, Subgroup.relIndex, hsub, Subgroup.index_bot]
  have hmul_idx : Nat.card S * K.index = U.index := by
    rw [← hrel]; exact Subgroup.relIndex_mul_index (le_sup_left : U ≤ K)
  have hU_idx_pos : 0 < U.index := by
    rw [index_congruenceAutSubgroup H hl1 hl]
    have : Finite (Group0 H.tors ≃+ Group0 H.tors) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
    have : Finite (Matrix.GeneralLinearGroup (Fin k) (ZMod (p ^ l))) :=
      Finite.of_injective Units.val Units.val_injective
    exact mul_pos (mul_pos Nat.card_pos (pow_pos Nat.card_pos k)) Nat.card_pos
  have hS_ne : Nat.card S ≠ 0 := left_ne_zero_of_mul (hmul_idx.symm ▸ hU_idx_pos.ne')
  have hK_ne : K.index ≠ 0 := right_ne_zero_of_mul (hmul_idx.symm ▸ hU_idx_pos.ne')
  have : Finite (AutH ⧸ K) := Nat.finite_of_card_ne_zero hK_ne
  let _ : Fintype (AutH ⧸ K) := Fintype.ofFinite _
  let orb : AutH → Set (Fin k → GroupK H) := fun α ↦ {g | ∃ u ∈ U, g = fun i ↦ (α * u) (h i)}
  have hS_mem : ∀ s ∈ S, ∀ i : Fin k, s (h i) = h i := fun s hs ↦
    (mem_autFixInj_cokerPi hFin s).mp hs
  have horb_sub : ∀ α β : AutH, (orb α ∩ orb β).Nonempty → α⁻¹ * β ∈ K := by
    rintro α β ⟨g, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hg⟩⟩
    have hs : u₂⁻¹ * (β⁻¹ * α) * u₁ ∈ S := (mem_autFixInj_cokerPi hFin _).mpr fun i ↦ by
      have hi : (α * u₁) (h i) = (β * u₂) (h i) := congr_fun hg i
      change u₂.symm (β.symm (α (u₁ (h i)))) = h i
      rw [show α (u₁ (h i)) = (α * u₁) (h i) from rfl, hi]
      change u₂.symm (β.symm (β (u₂ (h i)))) = h i
      rw [β.symm_apply_apply, u₂.symm_apply_apply]
    have hmem : β⁻¹ * α ∈ K := by
      have h1 : β⁻¹ * α = u₂ * (u₂⁻¹ * (β⁻¹ * α) * u₁) * u₁⁻¹ := by group
      rw [h1]
      exact K.mul_mem (K.mul_mem ((le_sup_left : U ≤ K) hu₂) ((le_sup_right : S ≤ K) hs))
        ((le_sup_left : U ≤ K) (U.inv_mem hu₁))
    have hinv : α⁻¹ * β = (β⁻¹ * α)⁻¹ := by group
    rw [hinv]; exact K.inv_mem hmem
  have horb_eq : ∀ α β : AutH, α⁻¹ * β ∈ K → orb α = orb β := by
    intro α β hαβ
    have horb_le : ∀ γ δ : AutH, δ⁻¹ * γ ∈ K → orb γ ⊆ orb δ := by
      rintro γ δ hγδ g ⟨u, hu, rfl⟩
      obtain ⟨u₀, hu₀, s, hs, heq⟩ := Subgroup.mem_sup_of_normal_left.mp hγδ
      refine ⟨u₀ * (s * u * s⁻¹), U.mul_mem hu₀ (hU_norm.conj_mem u hu s),
        funext fun i ↦ ?_⟩
      have hγu : γ * u = δ * (u₀ * (s * u * s⁻¹)) * s := by
        have : γ = δ * (u₀ * s) := by rw [heq]; group
        rw [this]; group
      change (γ * u) (h i) = (δ * (u₀ * (s * u * s⁻¹))) (h i)
      rw [hγu]
      change (δ * (u₀ * (s * u * s⁻¹))) (s (h i)) = _
      rw [hS_mem s hs i]
    have hβα : β⁻¹ * α ∈ K := by
      have hinv : β⁻¹ * α = (α⁻¹ * β)⁻¹ := by group
      rw [hinv]; exact K.inv_mem hαβ
    exact le_antisymm (horb_le α β hβα) (horb_le β α hαβ)
  let orbCoset : (AutH ⧸ K) → Set (Fin k → GroupK H) :=
    Quotient.lift orb fun α β hab ↦ horb_eq α β (QuotientGroup.leftRel_apply.mp hab)
  have hdisj : Pairwise (Disjoint on orbCoset) := fun q₁ q₂ hne ↦ by
    revert hne
    refine Quotient.ind₂' (fun α β hne' ↦ ?_) q₁ q₂
    change Disjoint (orb α) (orb β)
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_int
    exact hne' (Quotient.sound' (QuotientGroup.leftRel_apply.mpr
      (horb_sub α β (Set.nonempty_iff_ne_empty.mpr hne_int))))
  have hunion : {g | ∃ α : AutH, g = fun i ↦ α (h i)} = ⋃ q : AutH ⧸ K, orbCoset q := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨α, hα⟩ ↦ ⟨QuotientGroup.mk α, ⟨1, U.one_mem, by simp [hα]⟩⟩, fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨α, rfl⟩ := Quotient.exists_rep q
    obtain ⟨u, _, hg⟩ := hq
    exact ⟨α * u, hg⟩
  have hL_open : IsOpen (leftCongruenceOrbit H l h) := by
    obtain ⟨U₀, hU₀, hcoset, _⟩ := leftCongruenceOrbit_coset H hl1 hl hFin
    rw [hcoset]
    exact isOpenMap_add_left h _ hU₀
  have hmeas : ∀ q : AutH ⧸ K, MeasurableSet (orbCoset q) ∧
      (haarProb (Fin k → GroupK H)).real (orbCoset q) =
        (haarProb (Fin k → GroupK H)).real (leftCongruenceOrbit H l h) := fun q ↦ by
    obtain ⟨α, rfl⟩ := Quotient.exists_rep q
    let eAdd : (Fin k → GroupK H) ≃+ (Fin k → GroupK H) :=
      { toFun := fun g i ↦ α (g i)
        invFun := fun g i ↦ α.symm (g i)
        left_inv := fun g ↦ funext fun i ↦ α.symm_apply_apply (g i)
        right_inv := fun g ↦ funext fun i ↦ α.apply_symm_apply (g i)
        map_add' := fun _ _ ↦ funext fun i ↦ map_add α _ _ }
    have hcont : Continuous eAdd :=
      continuous_pi fun i ↦ (continuous_linearEquiv_groupK H α).comp (continuous_apply i)
    have hcont_inv : Continuous eAdd.symm :=
      continuous_pi fun i ↦ (continuous_linearEquiv_groupK H α.symm).comp (continuous_apply i)
    let eHomeo : (Fin k → GroupK H) ≃ₜ (Fin k → GroupK H) :=
      { toEquiv := eAdd.toEquiv, continuous_toFun := hcont, continuous_invFun := hcont_inv }
    have himg : orbCoset (Quotient.mk'' α) = eHomeo '' leftCongruenceOrbit H l h := by
      ext g
      change (∃ u ∈ U, g = fun i ↦ (α * u) (h i)) ↔
        ∃ g₀ ∈ leftCongruenceOrbit H l h, eHomeo g₀ = g
      exact ⟨fun ⟨u, hu, hg⟩ ↦ ⟨fun i ↦ u (h i), ⟨u, hu, rfl⟩, hg.symm⟩,
        fun ⟨_, ⟨u, hu, rfl⟩, hg⟩ ↦ ⟨u, hu, hg.symm⟩⟩
    have hmap : (haarProb (Fin k → GroupK H)).map eHomeo.toMeasurableEquiv =
        haarProb (Fin k → GroupK H) := haarProb_map_addEquiv eAdd hcont
    refine ⟨(himg ▸ (eHomeo.isOpen_image.mpr hL_open)).measurableSet, ?_⟩
    conv_lhs =>
      rw [himg, ← hmap, Measure.real_def, MeasurableEquiv.map_apply]
    have hpre : (eHomeo.toMeasurableEquiv ⁻¹' (eHomeo '' leftCongruenceOrbit H l h)) =
        leftCongruenceOrbit H l h := Set.preimage_image_eq _ eHomeo.injective
    rw [hpre, ← Measure.real_def]
  rw [hunion, measureReal_iUnion_fintype hdisj (fun q ↦ (hmeas q).1)]
  simp_rw [(hmeas _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index]
  have hK_real : (K.index : ℝ) = (U.index : ℝ) / (Nat.card S : ℝ) := by
    have hS0 : (Nat.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne
    have hmulR : (K.index : ℝ) * (Nat.card S : ℝ) = (U.index : ℝ) := by
      exact_mod_cast (mul_comm K.index (Nat.card S)).trans hmul_idx
    exact eq_div_of_mul_eq hS0 hmulR
  rw [hK_real, div_mul_eq_mul_div, mul_comm (U.index : ℝ), ← differentialkRatio_def,
    lem_differentialk H hl1 hl hFin, div_div, mul_comm (Nat.card _ : ℝ) _]

/-- Rank-$1$ Haar Orbit-Stabilizer Theorem (`\label{hlemma}`, L2372–2383): Specialization of
`haarProb_autOrbit_groupK` to $k = 1$. -/
theorem haarProb_autOrbit_groupK_one {p : ℕ} [Fact p.Prime] (H : Xk p 1)
    {h : Fin 1 → GroupK H} (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p 1 h)) :
    (haarProb (Fin 1 → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      (((p : ℝ) - 1) / p) * (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ) *
        (Nat.card (Group0 H.tors) : ℝ) /
        ((Nat.card (AutFixInj (cokerPiShortExact H h hFin)) : ℝ) *
          (Nat.card (GroupK H ⧸ cokerPiSubmodule p 1 h) : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hck : c0 p / ck p 1 = ((p : ℝ) - 1) / p := by
    rw [c1_eq hp]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
    have hc0 : c0 p ≠ 0 := (c0_pos hp).ne'
    field_simp
  rw [haarProb_autOrbit_groupK H hFin, hck, pow_one, pow_one]

end HaarOrbitStabilizer

end Papers.arxiv_2408_06492
