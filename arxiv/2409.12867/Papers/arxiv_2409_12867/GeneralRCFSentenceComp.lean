module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.BirationalWitness
public import Papers.arxiv_2409_12867.GeneralRCFRealize
public import Papers.arxiv_2409_12867.GeneralRCFSentenceDefs
public import Papers.arxiv_2409_12867.LocalTorusDensity

import Papers.arxiv_2409_12867.DimensionDichotomy
import TauCeti.ModelTheory.Order

/-!
# Component Formula Realization Semantics (`arXiv:2409.12867v1`, Proposition 3.3)

This module proves semantic realization equivalences over `ℝ` for single-component validity formulas
(`realize_compValidFormula`) together with the coefficient extraction helpers `compF`, `compH`,
`compG`, and `compEmb`.
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring Set

section GeneralComponentSemantics

/-- Local `FirstOrder.Ring.CompatibleRing` structure on `ℝ`. -/
local instance instCompatibleRingReal'' : CompatibleRing ℝ := compatibleRingOfRing ℝ
/-- Local `Language.order.Structure` structure on `ℝ`. -/
local instance instOrderStructureReal'' : Language.order.Structure ℝ :=
  Language.orderStructure ℝ

private lemma finLastEquiv_X_last' (d : ℕ) :
    finLastEquiv d ℂ (MvPolynomial.X (Fin.last d)) = Polynomial.X := by
  rw [← finLastEquiv_symm_X d ℂ, AlgEquiv.apply_symm_apply]

private lemma finLastEquiv_X_castSucc' (d : ℕ) (i : Fin d) :
    finLastEquiv d ℂ (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  have h : (MvPolynomial.X i.castSucc : MvPolynomial (Fin (d + 1)) ℂ) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.X i) := by simp
  rw [h, ← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply]

private lemma natDegree_finLastEquiv_le {d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ)
    (m : ℕ) (hdeg : F.degreeOf (Fin.last d) ≤ m) :
    (finLastEquiv d ℂ F).natDegree ≤ m := by
  rw [← MvPolynomial.support_sum_monomial_coeff F, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hmon : finLastEquiv d ℂ (MvPolynomial.monomial s (F.coeff s)) =
      Polynomial.C (MvPolynomial.C (F.coeff s) *
        ∏ i : Fin d, MvPolynomial.X i ^ (s i.castSucc)) *
        Polynomial.X ^ (s (Fin.last d)) := by
    have hC : finLastEquiv d ℂ (MvPolynomial.C (F.coeff s)) =
        Polynomial.C (MvPolynomial.C (F.coeff s)) := AlgEquiv.commutes (finLastEquiv d ℂ) _
    rw [MvPolynomial.monomial_eq, map_mul, hC, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      map_prod, Fin.prod_univ_castSucc, map_mul, map_prod]
    simp only [map_pow, finLastEquiv_X_last', finLastEquiv_X_castSucc']
    simp only [← Polynomial.C_pow]
    rw [← mul_assoc, ← map_prod Polynomial.C, ← Polynomial.C_mul]
  dsimp only [Function.comp_apply]
  rw [hmon]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    ((MvPolynomial.le_degreeOf_of_mem_support (Fin.last d) hs).trans hdeg)

private lemma degreeOf_last_le_natDegree_finLastEquiv {d : ℕ}
    (F : MvPolynomial (Fin (d + 1)) ℂ) :
    F.degreeOf (Fin.last d) ≤ (finLastEquiv d ℂ F).natDegree := by
  let P := finLastEquiv d ℂ F
  have hF : F = (finLastEquiv d ℂ).symm P := ((finLastEquiv d ℂ).symm_apply_apply F).symm
  nth_rw 1 [hF, Polynomial.as_sum_support_C_mul_X_pow P]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [map_mul, map_pow, finLastEquiv_symm_C, finLastEquiv_symm_X]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hren : ∀ q : MvPolynomial (Fin d) ℂ,
      (MvPolynomial.rename Fin.castSucc q).degreeOf (Fin.last d) = 0 := fun q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb =>
      rw [map_add, ← Nat.le_zero]
      exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ha.le hb.le)
    | mul_X a i ha =>
      rw [map_mul, MvPolynomial.rename_X, ← Nat.le_zero]
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      rw [ha, zero_add, MvPolynomial.degreeOf_X]
      simp [Fin.castSucc_ne_last i |>.symm]
  rw [hren (P.coeff k), zero_add, MvPolynomial.degreeOf_X_self_pow]
  exact Polynomial.le_natDegree_of_mem_supp k hk

lemma natDegree_finLastEquiv_eq_degreeOf {d : ℕ} (F : MvPolynomial (Fin (d + 1)) ℂ) :
    (finLastEquiv d ℂ F).natDegree = F.degreeOf (Fin.last d) :=
  le_antisymm (natDegree_finLastEquiv_le F _ le_rfl) (degreeOf_last_le_natDegree_finLastEquiv F)

private lemma degreeOf_mul_eq_of_ne_zero {d : ℕ} {A B : MvPolynomial (Fin (d + 1)) ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (v : Fin (d + 1)) :
    (A * B).degreeOf v = A.degreeOf v + B.degreeOf v := by
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap v (Fin.last d)
  let e : MvPolynomial (Fin (d + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin d) ℂ) :=
    (MvPolynomial.renameEquiv ℂ σ).trans (finLastEquiv d ℂ)
  have he_deg : ∀ p : MvPolynomial (Fin (d + 1)) ℂ, (e p).natDegree = p.degreeOf v := fun p ↦ by
    change (finLastEquiv d ℂ (MvPolynomial.rename σ p)).natDegree = p.degreeOf v
    rw [natDegree_finLastEquiv_eq_degreeOf]
    have hσ : σ v = Fin.last d := Equiv.swap_apply_left v (Fin.last d)
    rw [← hσ, MvPolynomial.degreeOf_rename_of_injective σ.injective v]
  rw [← he_deg (A * B), ← he_deg A, ← he_deg B, map_mul]
  exact Polynomial.natDegree_mul (mt (map_eq_zero_iff e e.injective).1 hA)
    (mt (map_eq_zero_iff e e.injective).1 hB)

private lemma eq_C_of_isUnit_mvPoly {d : ℕ} {A : MvPolynomial (Fin (d + 1)) ℂ}
    (hA : IsUnit A) : ∃ c₀ : ℂ, A = MvPolynomial.C c₀ := by
  rcases hA with ⟨u, rfl⟩
  have hu0 : (u : MvPolynomial (Fin (d + 1)) ℂ) ≠ 0 := Units.ne_zero u
  have hinv0 : ((u⁻¹ : Units _) : MvPolynomial (Fin (d + 1)) ℂ) ≠ 0 := Units.ne_zero u⁻¹
  have hdeg0 : ∀ v : Fin (d + 1), (u : MvPolynomial (Fin (d + 1)) ℂ).degreeOf v = 0 := fun v ↦ by
    have hmul := degreeOf_mul_eq_of_ne_zero hu0 hinv0 v
    rw [Units.mul_inv, MvPolynomial.degreeOf_one] at hmul
    omega
  refine ⟨(u : MvPolynomial (Fin (d + 1)) ℂ).coeff 0, ?_⟩
  rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C, ← Nat.le_zero]
  refine Finset.sup_le fun s hs ↦ ?_
  have hs0 : ∀ v : Fin (d + 1), s v = 0 := fun v ↦
    Nat.le_zero.1 ((MvPolynomial.le_degreeOf_of_mem_support v hs).trans_eq (hdeg0 v))
  simp [Finsupp.sum_fintype, hs0]

lemma mvPoly_eq_zero_of_forall_eval {v : ℕ} (p : MvPolynomial (Fin v) ℂ)
    (hp : ∀ z : Fin v → ℂ, MvPolynomial.eval z p = 0) : p = 0 :=
  eval_eq_zero_of_pi_infinite (fun _ ↦ infinite_unitCircle) p fun z _ ↦ hp z

lemma isClosed_euclidean_of_isAlgebraicVariety {n : ℕ} {W : Set (Fin n → ℂ)}
    (hW : IsAlgebraicVariety W) : IsClosed W := by
  rw [isAlgebraicVariety_def] at hW
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hW
  have heq : MvPolynomial.zeroLocus ℂ I =
      ⋂ p ∈ I, {z : Fin n → ℂ | MvPolynomial.eval z p = 0} := by
    ext z
    simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_def]
  rw [heq]
  have hcont : ∀ p : MvPolynomial (Fin n) ℂ, Continuous fun z : Fin n → ℂ ↦ MvPolynomial.eval z p :=
    fun p ↦ by
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.eval_C]
        exact continuous_const
      | add a b ha hb =>
        convert (continuous_add (M := ℂ)).comp (ha.prodMk hb) using 1
        ext z; simp
      | mul_X a i ha =>
        convert (continuous_mul (M := ℂ)).comp (ha.prodMk (continuous_apply i)) using 1
        ext z; simp
  exact isClosed_biInter fun p _ ↦ isClosed_eq (hcont p) continuous_const

lemma validCompSpecBool_iff (n : ℕ) (s : List ℕ × ℕ × ℕ) :
    validCompSpecBool n s = true ↔
      s.1.Nodup ∧ (∀ c ∈ s.1, c < n) ∧ 1 ≤ s.2.2 ∧ s.2.2 ≤ s.2.1 := by
  simp [validCompSpecBool_def, Bool.and_eq_true, and_assoc]


/-! ### Component Validity Equivalence -/

/-- Component polynomial `F_s(T, U)` extracted from RCF witness coordinates. -/
noncomputable def compF {k : ℕ} (n : ℕ) (xs : Fin k → ℝ) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    MvPolynomial (Fin (s.1.length + 1)) ℂ :=
  mvPolyOfCoeffs (s.1.length + 1) (expsBoxTU s.1.length s.2.1 s.2.2)
    (tupleAt xs (expsBoxTU s.1.length s.2.1 s.2.2).length coeffOff
      (by have h := compVarCount_def n s ▸ hc; dsimp only at h; omega))

lemma compF_def {k : ℕ} (n : ℕ) (xs : Fin k → ℝ) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    compF n xs coeffOff s hc = mvPolyOfCoeffs (s.1.length + 1) (expsBoxTU s.1.length s.2.1 s.2.2)
      (tupleAt xs (expsBoxTU s.1.length s.2.1 s.2.2).length coeffOff
        (by have h := compVarCount_def n s ▸ hc; dsimp only at h; omega)) := by rfl

/-- Birational denominator polynomial `h_s(T)` extracted from RCF witness coordinates. -/
noncomputable def compH {k : ℕ} (n : ℕ) (xs : Fin k → ℝ) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    MvPolynomial (Fin s.1.length) ℂ :=
  let ltu := (expsBoxTU s.1.length s.2.1 s.2.2).length
  mvPolyOfCoeffs s.1.length (expsBox s.1.length s.2.1)
    (tupleAt xs (expsBox s.1.length s.2.1).length (coeffOff + 2 * ltu)
      (by have h := compVarCount_def n s ▸ hc; dsimp only at h; omega))

lemma compH_def {k : ℕ} (n : ℕ) (xs : Fin k → ℝ) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    compH n xs coeffOff s hc =
      mvPolyOfCoeffs s.1.length (expsBox s.1.length s.2.1)
        (tupleAt xs (expsBox s.1.length s.2.1).length
          (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length)
          (by have h := compVarCount_def n s ▸ hc; dsimp only at h; omega)) := by rfl

/-- Birational inverse coordinate numerators `g_{s,j}(T, U)` from RCF witness coordinates. -/
noncomputable def compG {k : ℕ} (n : ℕ) (xs : Fin k → ℝ) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    Fin n → MvPolynomial (Fin (s.1.length + 1)) ℂ :=
  let expsTU := expsBoxTU s.1.length s.2.1 s.2.2
  let ltu := expsTU.length
  let lt := (expsBox s.1.length s.2.1).length
  let gBaseOff := coeffOff + 2 * ltu + 2 * lt
  fun j ↦ mvPolyOfCoeffs (s.1.length + 1) expsTU fun t ↦
    tupleAt xs (n * ltu) gBaseOff
      (by
        have h := compVarCount_def n s ▸ hc
        dsimp only [gBaseOff, ltu, lt, expsTU] at h ⊢
        rw [Nat.mul_assoc] at h
        omega)
      ⟨j.1 * ltu + t.1, by have := t.2; nlinarith [j.2]⟩

lemma compG_def {k : ℕ} (n : ℕ) (xs : Fin k → ℝ) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    compG n xs coeffOff s hc =
      let expsTU := expsBoxTU s.1.length s.2.1 s.2.2
      let ltu := expsTU.length
      let lt := (expsBox s.1.length s.2.1).length
      let gBaseOff := coeffOff + 2 * ltu + 2 * lt
      fun j ↦ mvPolyOfCoeffs (s.1.length + 1) expsTU fun t ↦
        tupleAt xs (n * ltu) gBaseOff
          (by
            have h := compVarCount_def n s ▸ hc
            dsimp only [gBaseOff, ltu, lt, expsTU] at h ⊢
            rw [Nat.mul_assoc] at h
            omega)
          ⟨j.1 * ltu + t.1, by have := t.2; nlinarith [j.2]⟩ := by rfl

/-- Coordinate projection embedding `Fin s.1.length ↪ Fin n` determined by a component spec. -/
noncomputable def compEmb {n : ℕ} (s : List ℕ × ℕ × ℕ)
    (hnodup : s.1.Nodup) (hbd : ∀ c ∈ s.1, c < n) : Fin s.1.length ↪ Fin n where
  toFun i := ⟨s.1[i.1], hbd _ (List.getElem_mem i.2)⟩
  inj' i₁ i₂ heq := Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 (Fin.mk.inj heq))

lemma compEmb_apply {n : ℕ} (s : List ℕ × ℕ × ℕ)
    (hnodup : s.1.Nodup) (hbd : ∀ c ∈ s.1, c < n) (i : Fin s.1.length) :
    compEmb s hnodup hbd i = ⟨s.1[i.1], hbd _ (List.getElem_mem i.2)⟩ := by rfl

lemma compF_finAppend_left {k m : ℕ} (n : ℕ) (xs : Fin k → ℝ) (ys : Fin m → ℝ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    compF n (finAppend xs ys) coeffOff s (by omega) = compF n xs coeffOff s hc := by
  rw [compF_def, compF_def]
  rw [tupleAt_finAppend_left]

lemma compH_finAppend_left {k m : ℕ} (n : ℕ) (xs : Fin k → ℝ) (ys : Fin m → ℝ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    compH n (finAppend xs ys) coeffOff s (by omega) = compH n xs coeffOff s hc := by
  rw [compH_def, compH_def]
  rw [tupleAt_finAppend_left]

lemma compG_finAppend_left {k m : ℕ} (n : ℕ) (xs : Fin k → ℝ) (ys : Fin m → ℝ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    compG n (finAppend xs ys) coeffOff s (by omega) = compG n xs coeffOff s hc := by
  funext j
  rw [compG_def, compG_def]
  dsimp only
  congr 1; funext t
  rw [tupleAt_finAppend_left _ _ _ _ (by
    have h := compVarCount_def n s ▸ hc; dsimp only at h; rw [Nat.mul_assoc] at h; omega)]

private lemma realize_compValid_nonzero {k : ℕ} (xs : Fin k → ℝ) (n : ℕ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    let d := s.1.length
    let expsT := expsBox d s.2.1
    let expsTU := expsBoxTU d s.2.1 s.2.2
    let hOff := coeffOff + 2 * expsTU.length
    (iterEx (k := k) (m := 2 * d)
      (cpxZeroFormula (evalCpxPolyTerm d hOff k expsT
        (by
          have ht := compVarCount_def n s ▸ hc
          dsimp only at ht; dsimp only [hOff, expsTU, expsT, d]; omega)
        (by omega))).not).Realize Empty.elim xs ↔
      compH n xs coeffOff s hc ≠ 0 := by
  intro d expsT expsTU hOff
  have hc' : coeffOff + (2 * expsTU.length + 2 * expsT.length + 2 * n * expsTU.length) ≤ k := by
    have ht := compVarCount_def n s ▸ hc; dsimp only at ht; exact ht
  rw [realize_iterEx_iff]
  simp only [BoundedFormula.realize_not, realize_cpxZero, realizeCpx_evalCpxPolyTerm]
  constructor
  · rintro ⟨ys, hne⟩ hh0
    apply hne
    have hhc : tupleAt (finAppend xs ys) expsT.length hOff (by omega) =
        tupleAt xs expsT.length hOff (by omega) :=
      tupleAt_finAppend_left _ _ _ _ (by omega)
    rw [hhc]
    change MvPolynomial.eval _ (compH n xs coeffOff s hc) = 0
    rw [hh0, map_zero]
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply mvPoly_eq_zero_of_forall_eval
    intro T
    have h0 := hall (cpxToRealVec T)
    have htu : tupleAt (finAppend xs (cpxToRealVec T)) d k (by dsimp only [d]; omega) = T := by
      simpa using (tupleAt_finAppend_right xs (cpxToRealVec T) d 0
        (by dsimp only [d]; omega)).trans (tupleAt_cpxToRealVec T)
    have hhc : tupleAt (finAppend xs (cpxToRealVec T)) expsT.length hOff (by omega) =
        tupleAt xs expsT.length hOff (by omega) :=
      tupleAt_finAppend_left _ _ _ _ (by omega)
    rw [htu, hhc] at h0
    exact h0

private lemma realize_compValid_lead {k : ℕ} (xs : Fin k → ℝ) (n : ℕ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    let d := s.1.length
    let m := s.2.2
    let expsT := expsBox d s.2.1
    let expsTU := expsBoxTU d s.2.1 m
    let hOff := coeffOff + 2 * expsTU.length
    (iterAll (k := k) (m := 2 * d)
      ((cpxZeroFormula (evalCpxPolyTerm d hOff k expsT
        (by
          have ht := compVarCount_def n s ▸ hc
          dsimp only at ht; dsimp only [hOff, expsTU, expsT, m, d]; omega)
        (by omega))).not.imp
        (cpxZeroFormula (evalLeadTerm d coeffOff k m expsTU
          (by
            have ht := compVarCount_def n s ▸ hc
            dsimp only at ht; dsimp only [expsTU, expsT, m, d]; omega)
          (by omega))).not)).Realize
        Empty.elim xs ↔
      (∀ T : Fin d → ℂ, MvPolynomial.eval T (compH n xs coeffOff s hc) ≠ 0 →
        MvPolynomial.eval T ((finLastEquiv d ℂ (compF n xs coeffOff s hc)).coeff m) ≠ 0) := by
  intro d m expsT expsTU hOff
  have hc' : coeffOff + (2 * expsTU.length + 2 * expsT.length + 2 * n * expsTU.length) ≤ k := by
    have ht := compVarCount_def n s ▸ hc; dsimp only at ht; exact ht
  rw [realize_iterAll_iff]
  dsimp only [expsT, expsTU]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_cpxZero,
    realizeCpx_evalCpxPolyTerm, realizeCpx_evalLeadTerm]
  constructor
  · intro H T hhT
    have h0 := H (cpxToRealVec T)
    have htu : tupleAt (finAppend xs (cpxToRealVec T)) d k (by dsimp only [d]; omega) = T := by
      simpa using (tupleAt_finAppend_right xs (cpxToRealVec T) d 0
        (by dsimp only [d]; omega)).trans (tupleAt_cpxToRealVec T)
    have hhc : tupleAt (finAppend xs (cpxToRealVec T)) (expsBox d s.2.1).length hOff
        (by dsimp only [expsT, expsTU, hOff] at hc' ⊢; omega) =
        tupleAt xs (expsBox d s.2.1).length hOff
          (by dsimp only [expsT, expsTU, hOff] at hc' ⊢; omega) :=
      tupleAt_finAppend_left _ _ _ _ (by dsimp only [expsT, expsTU, hOff] at hc' ⊢; omega)
    have hfc : tupleAt (finAppend xs (cpxToRealVec T)) (expsBoxTU d s.2.1 m).length coeffOff
        (by dsimp only [expsTU] at hc' ⊢; omega) =
        tupleAt xs (expsBoxTU d s.2.1 m).length coeffOff
          (by dsimp only [expsTU] at hc' ⊢; omega) :=
      tupleAt_finAppend_left _ _ _ _ (by dsimp only [expsTU] at hc' ⊢; omega)
    rw [htu, hhc, hfc] at h0
    exact h0 hhT
  · intro H ys hhT
    have hhc : tupleAt (finAppend xs ys) (expsBox d s.2.1).length hOff
        (by dsimp only [expsT, expsTU, hOff] at hc' ⊢; omega) =
        tupleAt xs (expsBox d s.2.1).length hOff
          (by dsimp only [expsT, expsTU, hOff] at hc' ⊢; omega) :=
      tupleAt_finAppend_left _ _ _ _ (by dsimp only [expsT, expsTU, hOff] at hc' ⊢; omega)
    have hfc : tupleAt (finAppend xs ys) (expsBoxTU d s.2.1 m).length coeffOff
        (by dsimp only [expsTU] at hc' ⊢; omega) =
        tupleAt xs (expsBoxTU d s.2.1 m).length coeffOff
          (by dsimp only [expsTU] at hc' ⊢; omega) :=
      tupleAt_finAppend_left _ _ _ _ (by dsimp only [expsTU] at hc' ⊢; omega)
    rw [hhc] at hhT
    rw [hfc]
    exact H (tupleAt (finAppend xs ys) s.1.length k (by omega)) hhT

private lemma realize_compValid_irred {k : ℕ} (xs : Fin k → ℝ) (n : ℕ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k)
    (hm1 : 1 ≤ s.2.2) (_hmD : s.2.2 ≤ s.2.1)
    (hh0 : compH n xs coeffOff s hc ≠ 0)
    (hlead0 : ∀ T : Fin s.1.length → ℂ, MvPolynomial.eval T (compH n xs coeffOff s hc) ≠ 0 →
      MvPolynomial.eval T
        ((finLastEquiv s.1.length ℂ (compF n xs coeffOff s hc)).coeff s.2.2) ≠ 0) :
    let d := s.1.length
    let expsTU := expsBoxTU d s.2.1 s.2.2
    let ltu := expsTU.length
    let k_AB := k + (2 * ltu + 2 * ltu)
    let k_ABTU := k_AB + 2 * (d + 1)
    let FTerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) coeffOff k_AB expsTU
      (by
        have ht := compVarCount_def n s ▸ hc
        dsimp only at ht; dsimp only [k_ABTU, k_AB, ltu, expsTU, d]; omega)
      (by dsimp only [k_ABTU]; omega)
    let ATerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) k k_AB expsTU
      (by dsimp only [k_ABTU, k_AB]; omega) (by dsimp only [k_ABTU]; omega)
    let BTerm_AB := evalCpxPolyTerm (k := k_ABTU) (d + 1) (k + 2 * ltu) k_AB expsTU
      (by dsimp only [k_ABTU, k_AB]; omega) (by dsimp only [k_ABTU]; omega)
    let allTU_eq := iterAll (k := k_AB) (m := 2 * (d + 1))
      (cpxEqFormula FTerm_AB (cpxMulTerm ATerm_AB BTerm_AB))
    let isConstA := isConstCpxPolyFormula (k := k_AB) (d + 1) k expsTU
      (by dsimp only [k_AB]; omega)
    let isConstB := isConstCpxPolyFormula (k := k_AB) (d + 1) (k + 2 * ltu) expsTU
      (by dsimp only [k_AB]; omega)
    (iterAll (k := k) (m := 2 * ltu + 2 * ltu)
      (allTU_eq.imp (isConstA ⊔ isConstB))).Realize Empty.elim xs ↔
      Irreducible (compF n xs coeffOff s hc) := by
  intro d expsTU ltu k_AB k_ABTU FTerm_AB ATerm_AB BTerm_AB allTU_eq isConstA isConstB
  let d := s.1.length
  let D := s.2.1
  let m := s.2.2
  let F := compF n xs coeffOff s hc
  let h := compH n xs coeffOff s hc
  have hc' : coeffOff + (2 * ltu + 2 * (expsBox d D).length + 2 * n * ltu) ≤ k := by
    have ht := compVarCount_def n s ▸ hc; dsimp only at ht; exact ht
  have hcoeff_ne : (finLastEquiv d ℂ F).coeff m ≠ 0 := by
    have hhex : ∃ T : Fin d → ℂ, MvPolynomial.eval T h ≠ 0 := by
      by_contra hall; push Not at hall; exact hh0 (mvPoly_eq_zero_of_forall_eval h hall)
    obtain ⟨T, hT⟩ := hhex
    intro hc0
    apply hlead0 T hT
    rw [hc0, map_zero]
  have hF_deg : (finLastEquiv d ℂ F).natDegree = m := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    rw [natDegree_finLastEquiv_eq_degreeOf]
    exact (degreeOf_mvPolyOfCoeffs_expsBoxTU _).2
  have hF_ne0 : F ≠ 0 := by
    intro hF0; apply hcoeff_ne; rw [hF0, map_zero, Polynomial.coeff_zero]
  have hF_nonunit : ¬ IsUnit F := by
    intro hunit
    obtain ⟨c₀, hc₀⟩ := eq_C_of_isUnit_mvPoly hunit
    have hdeg0 : F.degreeOf (Fin.last d) = 0 := by rw [hc₀, MvPolynomial.degreeOf_C]
    rw [← natDegree_finLastEquiv_eq_degreeOf, hF_deg] at hdeg0
    exact absurd hdeg0 (by dsimp [m]; omega)
  dsimp only [allTU_eq, isConstA, isConstB, FTerm_AB, ATerm_AB, BTerm_AB, k_ABTU, k_AB]
  rw [realize_iterAll_iff]
  constructor
  · intro hall
    refine ⟨hF_nonunit, fun A B hFAB ↦ ?_⟩
    have hA0 : A ≠ 0 := fun hA0 ↦ hF_ne0 (hFAB.trans (by simp [hA0]))
    have hB0 : B ≠ 0 := fun hB0 ↦ hF_ne0 (hFAB.trans (by simp [hB0]))
    have hbdF := degreeOf_mvPolyOfCoeffs_expsBoxTU
      (tupleAt xs ltu coeffOff (by dsimp only [ltu] at hc' ⊢; omega))
    have hA_T : ∀ i : Fin d, A.degreeOf i.castSucc ≤ D := fun i ↦ by
      have hm := degreeOf_mul_eq_of_ne_zero hA0 hB0 i.castSucc
      rw [← hFAB] at hm
      change F.degreeOf i.castSucc = A.degreeOf i.castSucc + B.degreeOf i.castSucc at hm
      have hi := hbdF.1 i
      change F.degreeOf i.castSucc ≤ D at hi
      omega
    have hA_U : A.degreeOf (Fin.last d) ≤ m := by
      have hm := degreeOf_mul_eq_of_ne_zero hA0 hB0 (Fin.last d)
      rw [← hFAB] at hm
      change F.degreeOf (Fin.last d) = A.degreeOf (Fin.last d) + B.degreeOf (Fin.last d) at hm
      have hi := hbdF.2
      change F.degreeOf (Fin.last d) ≤ m at hi
      omega
    have hB_T : ∀ i : Fin d, B.degreeOf i.castSucc ≤ D := fun i ↦ by
      have hm := degreeOf_mul_eq_of_ne_zero hA0 hB0 i.castSucc
      rw [← hFAB] at hm
      change F.degreeOf i.castSucc = A.degreeOf i.castSucc + B.degreeOf i.castSucc at hm
      have hi := hbdF.1 i
      change F.degreeOf i.castSucc ≤ D at hi
      omega
    have hB_U : B.degreeOf (Fin.last d) ≤ m := by
      have hm := degreeOf_mul_eq_of_ne_zero hA0 hB0 (Fin.last d)
      rw [← hFAB] at hm
      change F.degreeOf (Fin.last d) = A.degreeOf (Fin.last d) + B.degreeOf (Fin.last d) at hm
      have hi := hbdF.2
      change F.degreeOf (Fin.last d) ≤ m at hi
      omega
    obtain ⟨cA, hcA⟩ := exists_mvPolyOfCoeffs_expsBoxTU A hA_T hA_U
    obtain ⟨cB, hcB⟩ := exists_mvPolyOfCoeffs_expsBoxTU B hB_T hB_U
    have hl_eq : ltu = (expsBoxTU s.1.length D m).length := rfl
    let ys : Fin (2 * ltu + 2 * ltu) → ℝ := fun idx ↦
      if hidx : idx.1 < 2 * ltu then cpxToRealVec cA ⟨idx.1, hidx⟩
      else cpxToRealVec cB ⟨idx.1 - 2 * ltu, by have hidx2 := idx.2; rw [← hl_eq]; omega⟩
    have hys := hall ys
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_iterAll_iff] at hys
    have hA_slice : tupleAt (finAppend xs ys) ltu k (by omega) = cA := by
      have h0 : tupleAt (finAppend xs ys) ltu k (by omega) = tupleAt ys ltu 0 (by omega) :=
        tupleAt_finAppend_right xs ys ltu 0 (by omega)
      rw [h0]
      ext i; apply Complex.ext
      · have hi : 2 * i.1 < 2 * ltu := by omega
        simp [tupleAt_def, ys, hi, cpxToRealVec_def]
      · have hi : 2 * i.1 + 1 < 2 * ltu := by omega
        simp [tupleAt_def, ys, hi, cpxToRealVec_def, show (2 * i.1 + 1) / 2 = i.1 by omega]
    have hB_slice : tupleAt (finAppend xs ys) ltu (k + 2 * ltu) (by omega) = cB := by
      rw [tupleAt_finAppend_right xs ys ltu (2 * ltu) (by omega)]
      ext i; apply Complex.ext
      · have hi : ¬ (2 * ltu + 2 * i.1 < 2 * ltu) := by omega
        simp [tupleAt_def, ys, hi, cpxToRealVec_def]
      · have hi : ¬ (2 * ltu + 2 * i.1 + 1 < 2 * ltu) := by omega
        simp [tupleAt_def, ys, hi, cpxToRealVec_def,
          show 2 * ltu + 2 * i.1 + 1 - 2 * ltu = 2 * i.1 + 1 by omega,
          show (2 * i.1 + 1) / 2 = i.1 by omega]
    have hF_slice : tupleAt (finAppend xs ys) ltu coeffOff
        (by dsimp only [ltu] at hc' ⊢; omega) =
        tupleAt xs ltu coeffOff (by dsimp only [ltu] at hc' ⊢; omega) :=
      tupleAt_finAppend_left _ _ _ _ (by dsimp only [ltu] at hc' ⊢; omega)
    have hallTU : ∀ ysTU : Fin (2 * (d + 1)) → ℝ,
        ((cpxEqFormula FTerm_AB (cpxMulTerm ATerm_AB BTerm_AB)).Realize Empty.elim
          (finAppend (finAppend xs ys) ysTU)) := by
      intro ysTU
      dsimp only [FTerm_AB, ATerm_AB, BTerm_AB, k_ABTU, k_AB]
      rw [realize_cpxEq, realizeCpx_evalCpxPolyTerm, realizeCpx_cpxMul,
        realizeCpx_evalCpxPolyTerm, realizeCpx_evalCpxPolyTerm]
      have hF_s : tupleAt (finAppend (finAppend xs ys) ysTU) ltu coeffOff
          (by dsimp only [ltu] at hc' ⊢; omega) =
          tupleAt xs ltu coeffOff (by dsimp only [ltu] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _ (by dsimp only [ltu] at hc' ⊢; omega), hF_slice]
      have hA_s : tupleAt (finAppend (finAppend xs ys) ysTU) ltu k (by omega) = cA := by
        rw [tupleAt_finAppend_left _ _ _ _ (by omega), hA_slice]
      have hB_s : tupleAt (finAppend (finAppend xs ys) ysTU) ltu (k + 2 * ltu)
          (by omega) = cB := by
        rw [tupleAt_finAppend_left _ _ _ _ (by omega), hB_slice]
      dsimp only [d, D, m, expsTU, ltu] at hF_s hA_s hB_s ⊢
      rw [hF_s, hA_s, hB_s, hcA, hcB]
      change MvPolynomial.eval _ (compF n xs coeffOff s hc) =
        MvPolynomial.eval _ A * MvPolynomial.eval _ B
      rw [hFAB, MvPolynomial.eval_mul]
    obtain hCA | hCB := hys hallTU
    · rw [realize_isConstCpxPolyFormula _ _ _ _ _ (expsBoxTU_nodup d D m)
        (fun e he ↦ (expsBoxTU_length_and_bound d D m e he).1)] at hCA
      rw [hA_slice, hcA] at hCA
      obtain ⟨c₀, rfl⟩ := hCA
      have hc₀ : c₀ ≠ 0 := fun h0 ↦ hA0 (by simp [h0])
      exact Or.inl (IsUnit.map MvPolynomial.C (Ne.isUnit hc₀))
    · rw [realize_isConstCpxPolyFormula _ _ _ _ _ (expsBoxTU_nodup d D m)
        (fun e he ↦ (expsBoxTU_length_and_bound d D m e he).1)] at hCB
      rw [hB_slice, hcB] at hCB
      obtain ⟨c₀, rfl⟩ := hCB
      have hc₀ : c₀ ≠ 0 := fun h0 ↦ hB0 (by simp [h0])
      exact Or.inr (IsUnit.map MvPolynomial.C (Ne.isUnit hc₀))
  · intro hF_irr ys
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_sup, realize_iterAll_iff]
    intro hallTU
    let A := mvPolyOfCoeffs (d + 1) expsTU (tupleAt (finAppend xs ys) ltu k (by omega))
    let B := mvPolyOfCoeffs (d + 1) expsTU
      (tupleAt (finAppend xs ys) ltu (k + 2 * ltu) (by omega))
    have hFAB : F = A * B := by
      rw [← sub_eq_zero]
      apply mvPoly_eq_zero_of_forall_eval
      intro z
      have hz := hallTU (cpxToRealVec z)
      rw [realize_cpxEq, realizeCpx_evalCpxPolyTerm, realizeCpx_cpxMul,
        realizeCpx_evalCpxPolyTerm, realizeCpx_evalCpxPolyTerm] at hz
      have hF_s : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec z)) ltu coeffOff
          (by dsimp only [ltu] at hc' ⊢; omega) =
          tupleAt xs ltu coeffOff (by dsimp only [ltu] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _ (by dsimp only [ltu] at hc' ⊢; omega),
          tupleAt_finAppend_left _ _ _ _ (by dsimp only [ltu] at hc' ⊢; omega)]
      have hA_s : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec z)) ltu k (by omega) =
          tupleAt (finAppend xs ys) ltu k (by omega) :=
        tupleAt_finAppend_left _ _ _ _ (by omega)
      have hB_s : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec z)) ltu (k + 2 * ltu)
          (by omega) = tupleAt (finAppend xs ys) ltu (k + 2 * ltu) (by omega) :=
        tupleAt_finAppend_left _ _ _ _ (by omega)
      have hz_s : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec z)) (d + 1)
          (k + (2 * ltu + 2 * ltu)) (by omega) = z := by
        simpa using (tupleAt_finAppend_right (finAppend xs ys) (cpxToRealVec z) (d + 1) 0
          (by dsimp only [d]; omega)).trans (tupleAt_cpxToRealVec z)
      dsimp only [d, D, m, expsTU, ltu] at hF_s hA_s hB_s hz_s ⊢
      rw [hF_s, hA_s, hB_s, hz_s] at hz
      simp only [map_sub, map_mul, sub_eq_zero]
      exact hz
    obtain huA | huB := hF_irr.isUnit_or_isUnit hFAB
    · refine Or.inl ?_
      rw [realize_isConstCpxPolyFormula _ _ _ _ _ (expsBoxTU_nodup d D m)
        (fun e he ↦ (expsBoxTU_length_and_bound d D m e he).1)]
      exact eq_C_of_isUnit_mvPoly huA
    · refine Or.inr ?_
      rw [realize_isConstCpxPolyFormula _ _ _ _ _ (expsBoxTU_nodup d D m)
        (fun e he ↦ (expsBoxTU_length_and_bound d D m e he).1)]
      exact eq_C_of_isUnit_mvPoly huB

private lemma realize_compValid_coord {k : ℕ} (xs : Fin k → ℝ) (n : ℕ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k)
    (hnodup : s.1.Nodup) (hbd : ∀ c ∈ s.1, c < n) :
    let d := s.1.length
    let D := s.2.1
    let m := s.2.2
    let expsT := expsBox d D
    let expsTU := expsBoxTU d D m
    let ltu := expsTU.length
    let hOff := coeffOff + 2 * ltu
    let gBaseOff := hOff + 2 * expsT.length
    let k_TU := k + 2 * (d + 1)
    let hTerm_TU := evalCpxPolyTerm (k := k_TU) d hOff k expsT
      (by
        have ht := compVarCount_def n s ▸ hc
        dsimp only at ht; dsimp only [hOff, k_TU, ltu, expsTU, expsT, d, D, m]; omega)
      (by dsimp only [k_TU]; omega)
    ((s.1.foldl
      (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
        if hst : st.1 < d ∧ c < n then
          let gcTerm := evalCpxPolyTerm (k := k_TU) (d + 1) (gBaseOff + 2 * c * ltu) k expsTU
            (by
              have ht := compVarCount_def n s ▸ hc; dsimp only at ht
              have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu :=
                Nat.mul_le_mul_right _ (by omega)
              dsimp only [gBaseOff, hOff, k_TU]; nlinarith)
            (by dsimp only [k_TU]; omega)
          let Ti : lOring.Term (Empty ⊕ Fin k_TU) × lOring.Term (Empty ⊕ Fin k_TU) :=
            (rVarTerm ⟨k + 2 * st.1, by omega⟩, rVarTerm ⟨k + 2 * st.1 + 1, by omega⟩)
          let eqAll := iterAll (k := k) (m := 2 * (d + 1))
            (cpxEqFormula gcTerm (cpxMulTerm hTerm_TU Ti))
          (st.1 + 1, st.2 ⊓ eqAll)
        else (st.1 + 1, st.2))
      (0, ⊤)).2).Realize Empty.elim xs ↔
      ∀ i : Fin d, ∀ (T : Fin d → ℂ) (U : ℂ),
        MvPolynomial.eval (Fin.snoc T U) (compG n xs coeffOff s hc (compEmb s hnodup hbd i)) =
          MvPolynomial.eval T (compH n xs coeffOff s hc) * T i := by
  intro d D m expsT expsTU ltu hOff gBaseOff k_TU hTerm_TU
  have hc' : coeffOff + (2 * ltu + 2 * expsT.length + 2 * n * ltu) ≤ k := by
    have ht := compVarCount_def n s ▸ hc; dsimp only at ht; exact ht
  have haux : ∀ (l : List ℕ) (j : ℕ) (φ : lOring.BoundedFormula Empty k),
      (∀ c ∈ l, c < n) → j + l.length ≤ d →
      ((l.foldl (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
        if hst : st.1 < d ∧ c < n then
          let gcTerm := evalCpxPolyTerm (k := k_TU) (d + 1)
            (gBaseOff + 2 * c * ltu) k expsTU
            (by
              have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu :=
                Nat.mul_le_mul_right _ (by omega)
              dsimp only [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp only [k_TU]; omega)
          let Ti : lOring.Term (Empty ⊕ Fin k_TU) × lOring.Term (Empty ⊕ Fin k_TU) :=
            (rVarTerm ⟨k + 2 * st.1, by omega⟩, rVarTerm ⟨k + 2 * st.1 + 1, by omega⟩)
          let eqAll := iterAll (k := k) (m := 2 * (d + 1))
            (cpxEqFormula gcTerm (cpxMulTerm hTerm_TU Ti))
          (st.1 + 1, st.2 ⊓ eqAll)
        else (st.1 + 1, st.2)) (j, φ)).2.Realize Empty.elim xs ↔
        φ.Realize Empty.elim xs ∧
        ∀ (t : Fin l.length) (hc_t : l[t.1] < n) (hj_t : j + t.1 < d),
          ∀ (T : Fin d → ℂ) (U : ℂ),
            MvPolynomial.eval (Fin.snoc T U) (compG n xs coeffOff s hc ⟨l[t.1], hc_t⟩) =
              MvPolynomial.eval T (compH n xs coeffOff s hc) * T ⟨j + t.1, hj_t⟩) := by
    intro l
    induction l with
    | nil => intro _ _ _ _; simp
    | cons c cs ih =>
      intro j φ hlc hjl
      simp only [List.foldl_cons]
      have hjd : j < d := by simp at hjl; omega
      have hcn : c < n := hlc c List.mem_cons_self
      have hcs : ∀ c' ∈ cs, c' < n := fun c' hc' ↦ hlc c' (List.mem_cons_of_mem c hc')
      simp only [hjd, hcn, and_self, ↓reduceDIte]
      rw [ih (j + 1) _ hcs (by simp at hjl; omega),
        BoundedFormula.realize_inf, realize_iterAll_iff]
      let gcTerm_c := evalCpxPolyTerm (k := k_TU) (d + 1)
        (gBaseOff + 2 * c * ltu) k expsTU
        (by
          have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu :=
            Nat.mul_le_mul_right _ (by omega)
          dsimp only [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp only [k_TU]; omega)
      let Ti_c : lOring.Term (Empty ⊕ Fin k_TU) × lOring.Term (Empty ⊕ Fin k_TU) :=
        (rVarTerm ⟨k + 2 * j, by omega⟩, rVarTerm ⟨k + 2 * j + 1, by omega⟩)
      have heq_c :
          (∀ ys : Fin (2 * (d + 1)) → ℝ,
            (cpxEqFormula gcTerm_c (cpxMulTerm hTerm_TU Ti_c)).Realize Empty.elim
              (finAppend xs ys)) ↔
            (∀ (T : Fin d → ℂ) (U : ℂ),
              MvPolynomial.eval (Fin.snoc T U) (compG n xs coeffOff s hc ⟨c, hcn⟩) =
                MvPolynomial.eval T (compH n xs coeffOff s hc) * T ⟨j, hjd⟩) := by
        dsimp only [gcTerm_c, Ti_c, hTerm_TU, k_TU]
        simp only [realize_cpxEq, realizeCpx_evalCpxPolyTerm, realizeCpx_cpxMul]
        constructor
        · intro H T U
          have hz := H (cpxToRealVec (Fin.snoc T U))
          have htu : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) (d + 1) k
              (by omega) = Fin.snoc T U := by
            simpa using (tupleAt_finAppend_right xs (cpxToRealVec (Fin.snoc T U)) (d + 1) 0
              (by dsimp only [d]; omega)).trans (tupleAt_cpxToRealVec (Fin.snoc T U))
          have htu' : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) d k (by omega) =
              T := by
            ext i
            have hr := congrFun htu i.castSucc
            simpa [tupleAt_def, Fin.snoc_castSucc] using hr
          have hTi : realizeCpx (finAppend xs (cpxToRealVec (Fin.snoc T U)))
              (rVarTerm ⟨k + 2 * j, by omega⟩, rVarTerm ⟨k + 2 * j + 1, by omega⟩) =
              T ⟨j, hjd⟩ := by
            have hr := congrFun htu (⟨j, hjd⟩ : Fin d).castSucc
            rw [Fin.snoc_castSucc] at hr
            simpa [realizeCpx_def, rRealize_var, tupleAt_def] using hr
          have hhc : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) expsT.length hOff
              (by omega) = tupleAt xs expsT.length hOff (by omega) :=
            tupleAt_finAppend_left _ _ _ _ (by omega)
          have hgc : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) ltu
              (gBaseOff + 2 * c * ltu)
              (by
                have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu :=
                  Nat.mul_le_mul_right _ (by omega)
                dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith) =
              fun t ↦ tupleAt xs (n * ltu) gBaseOff
                (by dsimp only [ltu, hOff, gBaseOff] at hc' ⊢; rw [Nat.mul_assoc] at hc'; omega)
                ⟨c * ltu + t.1, by have := t.2; nlinarith⟩ := by
            funext t
            have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
            simp only [tupleAt_def]
            congr 1
            · rw [finAppend_left xs _ ⟨gBaseOff + 2 * c * ltu + 2 * t.1, by
                have := t.2; dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith⟩]
              congr 1; ext; dsimp; ring
            · rw [finAppend_left xs _ ⟨gBaseOff + 2 * c * ltu + 2 * t.1 + 1, by
                have := t.2; dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith⟩]
              congr 1; ext; dsimp; ring
          rw [htu, htu', hTi, hhc, hgc] at hz
          exact hz
        · intro H ys
          let TU := tupleAt ys (d + 1) 0 (by dsimp only [d]; omega)
          have hsn : TU = Fin.snoc (Fin.init TU) (TU (Fin.last d)) := (Fin.snoc_init_self TU).symm
          have htu : tupleAt (finAppend xs ys) (d + 1) k (by omega) = TU :=
            tupleAt_finAppend_right xs ys (d + 1) 0 (by dsimp only [d]; omega)
          have htu' : tupleAt (finAppend xs ys) d k (by omega) = Fin.init TU := by
            ext i
            have hr := congrFun htu i.castSucc
            simpa [TU, tupleAt_def, Fin.init_def] using hr
          have hTi : realizeCpx (finAppend xs ys)
              (rVarTerm ⟨k + 2 * j, by omega⟩, rVarTerm ⟨k + 2 * j + 1, by omega⟩) =
              Fin.init TU ⟨j, hjd⟩ := by
            have hr := congrFun htu (⟨j, hjd⟩ : Fin d).castSucc
            simpa [TU, realizeCpx_def, rRealize_var, tupleAt_def, Fin.init_def] using hr
          have hhc : tupleAt (finAppend xs ys) expsT.length hOff (by omega) =
              tupleAt xs expsT.length hOff (by omega) :=
            tupleAt_finAppend_left _ _ _ _ (by omega)
          have hgc : tupleAt (finAppend xs ys) ltu (gBaseOff + 2 * c * ltu)
              (by
                have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu :=
                  Nat.mul_le_mul_right _ (by omega)
                dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith) =
              fun t ↦ tupleAt xs (n * ltu) gBaseOff
                (by dsimp only [ltu, hOff, gBaseOff] at hc' ⊢; rw [Nat.mul_assoc] at hc'; omega)
                ⟨c * ltu + t.1, by have := t.2; nlinarith⟩ := by
            funext t
            have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
            simp only [tupleAt_def]
            congr 1
            · rw [finAppend_left xs _ ⟨gBaseOff + 2 * c * ltu + 2 * t.1, by
                have := t.2; dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith⟩]
              congr 1; ext; dsimp; ring
            · rw [finAppend_left xs _ ⟨gBaseOff + 2 * c * ltu + 2 * t.1 + 1, by
                have := t.2; dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith⟩]
              congr 1; ext; dsimp; ring
          rw [htu, htu', hTi, hhc, hgc]
          nth_rw 1 [hsn]
          have H' := H (Fin.init TU) (TU (Fin.last d))
          rw [compG_def, compH_def] at H'
          exact H'
      rw [heq_c]
      constructor
      · rintro ⟨⟨hφ, hc0⟩, hrest⟩
        refine ⟨hφ, fun t ↦ ?_⟩
        refine Fin.cases (fun _ _ ↦ hc0) (fun t' hc' hj' ↦ ?_) t
        simpa [Nat.add_assoc, Nat.add_comm 1 t'.1] using
          hrest t' (by simpa using hc') (by simpa [Nat.add_assoc, Nat.add_comm 1 t'.1] using hj')
      · rintro ⟨hφ, hall⟩
        refine ⟨⟨hφ, hall ⟨0, by simp⟩ hcn hjd⟩, fun t' hc' hj' ↦ ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 t'.1] using
          hall ⟨t'.1 + 1, by simp⟩ (by simpa using hc')
            (by simpa [Nat.add_assoc, Nat.add_comm 1 t'.1] using hj')
  have h1 := haux s.1 0 ⊤ hbd (by simp [d])
  simp only [BoundedFormula.realize_top, true_and, zero_add] at h1
  rw [h1]
  exact ⟨fun H i ↦ H i (hbd _ (List.getElem_mem i.2)) i.2,
    fun H i _ hi ↦ H ⟨i.1, hi⟩⟩

private lemma realize_compValid_subset {k : ℕ} (xs : Fin k → ℝ) (n : ℕ) (P : List QIPoly)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    let d := s.1.length
    let expsT := expsBox d s.2.1
    let expsTU := expsBoxTU d s.2.1 s.2.2
    let ltu := expsTU.length
    let hOff := coeffOff + 2 * ltu
    let gBaseOff := hOff + 2 * expsT.length
    let k_TU := k + 2 * (d + 1)
    let k_TUZ := k_TU + 2 * n
    let hTerm_TU := evalCpxPolyTerm (k := k_TU) d hOff k expsT
      (by
        have ht := compVarCount_def n s ▸ hc
        dsimp only at ht; dsimp only [hOff, k_TU, ltu, expsTU, expsT, d]; omega)
      (by dsimp only [k_TU]; omega)
    let FTerm_TU := evalCpxPolyTerm (k := k_TU) (d + 1) coeffOff k expsTU
      (by
        have ht := compVarCount_def n s ▸ hc
        dsimp only at ht; dsimp only [k_TU, ltu, expsTU, expsT, d]; omega)
      (by dsimp only [k_TU]; omega)
    let hTerm_TUZ := evalCpxPolyTerm (k := k_TUZ) d hOff k expsT
      (by
        have ht := compVarCount_def n s ▸ hc
        dsimp only at ht; dsimp only [hOff, k_TUZ, k_TU, ltu, expsTU, expsT, d]; omega)
      (by dsimp only [k_TUZ, k_TU]; omega)
    let z_in_V := varietyFormula (k := k_TUZ) n k_TU (by dsimp only [k_TUZ]; omega) P
    let z_eq_g := ((List.range n).foldl
      (fun (φ : lOring.BoundedFormula Empty k_TUZ) j ↦
        if hj : j < n then
          let zj := (rVarTerm ⟨k_TU + 2 * j, by omega⟩, rVarTerm ⟨k_TU + 2 * j + 1, by omega⟩)
          let gj := evalCpxPolyTerm (k := k_TUZ) (d + 1) (gBaseOff + 2 * j * ltu) k expsTU
            (by
              have ht := compVarCount_def n s ▸ hc; dsimp only at ht
              have hmul : (2 * j + 2) * ltu ≤ (2 * n) * ltu :=
                Nat.mul_le_mul_right _ (by omega)
              dsimp only [gBaseOff, hOff, k_TUZ, k_TU]; nlinarith)
            (by dsimp only [k_TUZ, k_TU]; omega)
          φ ⊓ cpxEqFormula (cpxMulTerm hTerm_TUZ zj) gj
        else φ) ⊤)
    let ex_z_in_V := iterEx (k := k_TU) (m := 2 * n) (z_in_V ⊓ z_eq_g)
    (iterAll (k := k) (m := 2 * (d + 1))
      ((cpxZeroFormula FTerm_TU ⊓ (cpxZeroFormula hTerm_TU).not).imp ex_z_in_V)).Realize
        Empty.elim xs ↔
      rationalImage (compF n xs coeffOff s hc) (compH n xs coeffOff s hc)
        (compG n xs coeffOff s hc) ⊆ varietyOfQISystem n P := by
  intro d expsT expsTU ltu hOff gBaseOff k_TU k_TUZ hTerm_TU FTerm_TU hTerm_TUZ
    z_in_V z_eq_g ex_z_in_V
  let F := compF n xs coeffOff s hc
  let h := compH n xs coeffOff s hc
  let g := compG n xs coeffOff s hc
  have hc' : coeffOff + (2 * ltu + 2 * expsT.length + 2 * n * ltu) ≤ k := by
    have ht := compVarCount_def n s ▸ hc; dsimp only at ht; exact ht
  have hz_eq_realize : ∀ (ys : Fin (2 * (d + 1)) → ℝ) (zs : Fin (2 * n) → ℝ),
      z_eq_g.Realize Empty.elim (finAppend (finAppend xs ys) zs) ↔
        (∀ j : Fin n,
          MvPolynomial.eval (Fin.init (tupleAt ys (d + 1) 0 (by dsimp only [d]; omega))) h *
            tupleAt zs n 0 (by omega) j =
          MvPolynomial.eval
            (Fin.snoc (Fin.init (tupleAt ys (d + 1) 0 (by dsimp only [d]; omega)))
              (tupleAt ys (d + 1) 0 (by dsimp only [d]; omega) (Fin.last d))) (g j)) := by
    intro ys zs
    let xs' := finAppend (finAppend xs ys) zs
    let TU := tupleAt ys (d + 1) 0 (by dsimp only [d]; omega)
    let T := Fin.init TU
    let U := TU (Fin.last d)
    let z := tupleAt zs n 0 (by omega)
    have haux : ∀ (m₀ : ℕ) (hm : m₀ ≤ n) (φ : lOring.BoundedFormula Empty k_TUZ),
        ((List.range m₀).foldl (fun (φ : lOring.BoundedFormula Empty k_TUZ) j ↦
          if hj : j < n then
            let zj := (rVarTerm ⟨k_TU + 2 * j, by omega⟩,
              rVarTerm ⟨k_TU + 2 * j + 1, by omega⟩)
            let gj := evalCpxPolyTerm (k := k_TUZ) (d + 1) (gBaseOff + 2 * j * ltu) k expsTU
              (by
                have hmul : (2 * j + 2) * ltu ≤ (2 * n) * ltu :=
                  Nat.mul_le_mul_right _ (by omega)
                dsimp only [gBaseOff, hOff, k_TUZ, k_TU]; nlinarith)
              (by dsimp only [k_TUZ, k_TU]; omega)
            φ ⊓ cpxEqFormula (cpxMulTerm hTerm_TUZ zj) gj
          else φ) φ).Realize Empty.elim xs' ↔
          φ.Realize Empty.elim xs' ∧
          ∀ j : Fin m₀, MvPolynomial.eval T h * z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ =
            MvPolynomial.eval (Fin.snoc T U) (g ⟨j.1, lt_of_lt_of_le j.2 hm⟩) := by
      intro m₀
      induction m₀ with
      | zero => intro _ _; simp
      | succ m₀ ih =>
        intro hm φ
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hmn : m₀ < n := hm
        simp only [hmn, ↓reduceDIte, BoundedFormula.realize_inf, ih (Nat.le_of_lt hmn),
          realize_cpxEq, realizeCpx_cpxMul]
        let gj_m₀ := evalCpxPolyTerm (k := k_TUZ) (d + 1) (gBaseOff + 2 * m₀ * ltu) k expsTU
          (by
            have hmul : (2 * m₀ + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
            dsimp only [gBaseOff, hOff, k_TUZ, k_TU]; nlinarith)
          (by dsimp only [k_TUZ, k_TU]; omega)
        have heq_m :
            (realizeCpx xs' hTerm_TUZ * realizeCpx xs'
              (rVarTerm ⟨k_TU + 2 * m₀, by omega⟩,
               rVarTerm ⟨k_TU + 2 * m₀ + 1, by omega⟩) =
              realizeCpx xs' gj_m₀) ↔
              MvPolynomial.eval T h * z ⟨m₀, hmn⟩ =
                MvPolynomial.eval (Fin.snoc T U) (g ⟨m₀, hmn⟩) := by
          have htu : tupleAt xs' (d + 1) k (by omega) = Fin.snoc T U := by
            rw [Fin.snoc_init_self]
            rw [tupleAt_finAppend_left _ _ _ _ (by omega)]
            exact tupleAt_finAppend_right xs ys (d + 1) 0 (by dsimp only [d]; omega)
          have htu' : tupleAt xs' d k (by omega) = T := by
            ext i
            have hr := congrFun htu i.castSucc
            rw [Fin.snoc_castSucc] at hr
            simpa [T, TU, tupleAt_def, Fin.init_def] using hr
          have hz_j : realizeCpx xs'
              (rVarTerm ⟨k_TU + 2 * m₀, by omega⟩,
               rVarTerm ⟨k_TU + 2 * m₀ + 1, by omega⟩) = z ⟨m₀, hmn⟩ := by
            have hzr := congrFun
              (tupleAt_finAppend_right (finAppend xs ys) zs n 0 (by omega)) ⟨m₀, hmn⟩
            simpa [xs', z, k_TU, k_TUZ, realizeCpx_def, rRealize_var, tupleAt_def,
              Nat.add_assoc] using hzr
          have hhc : tupleAt xs' expsT.length hOff
              (by dsimp only [hOff, k_TUZ, k_TU] at hc' ⊢; omega) =
              tupleAt xs expsT.length hOff (by omega) := by
            rw [tupleAt_finAppend_left _ _ _ _ (by dsimp only [hOff, k_TUZ, k_TU] at hc' ⊢; omega),
              tupleAt_finAppend_left _ _ _ _ (by omega)]
          have hgc : tupleAt xs' ltu (gBaseOff + 2 * m₀ * ltu)
              (by
                have hmul : (2 * m₀ + 2) * ltu ≤ (2 * n) * ltu :=
                  Nat.mul_le_mul_right _ (by omega)
                dsimp only [gBaseOff, hOff, k_TUZ, k_TU] at hc' ⊢; nlinarith) =
              fun t ↦ tupleAt xs (n * ltu) gBaseOff
                (by dsimp only [ltu, hOff, gBaseOff] at hc' ⊢; rw [Nat.mul_assoc] at hc'; omega)
                ⟨m₀ * ltu + t.1, by have := t.2; nlinarith⟩ := by
            funext t
            have hmul : (2 * m₀ + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
            simp only [tupleAt_def]
            dsimp only [xs']
            congr 1
            · rw [finAppend_left (finAppend xs ys) zs ⟨gBaseOff + 2 * m₀ * ltu + 2 * t.1, by
                have := t.2; dsimp only [gBaseOff, hOff, k_TU] at hc' ⊢; nlinarith⟩,
                finAppend_left xs ys ⟨gBaseOff + 2 * m₀ * ltu + 2 * t.1, by
                have := t.2; dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith⟩]
              congr 1; ext; dsimp; ring
            · rw [finAppend_left (finAppend xs ys) zs ⟨gBaseOff + 2 * m₀ * ltu + 2 * t.1 + 1, by
                have := t.2; dsimp only [gBaseOff, hOff, k_TU] at hc' ⊢; nlinarith⟩,
                finAppend_left xs ys ⟨gBaseOff + 2 * m₀ * ltu + 2 * t.1 + 1, by
                have := t.2; dsimp only [gBaseOff, hOff] at hc' ⊢; nlinarith⟩]
              congr 1; ext; dsimp; ring
          dsimp only [hTerm_TUZ, gj_m₀]
          rw [realizeCpx_evalCpxPolyTerm, realizeCpx_evalCpxPolyTerm, htu, htu', hz_j, hhc, hgc]
          dsimp only [h, g, compH_def, compG_def]
          rfl
        rw [heq_m]
        constructor
        · rintro ⟨⟨hφ, hall⟩, hlast⟩
          refine ⟨hφ, fun j ↦ ?_⟩
          cases j using Fin.lastCases with
          | last => exact hlast
          | cast j' => exact hall j'
        · rintro ⟨hφ, hall⟩
          exact ⟨⟨hφ, fun j' ↦ hall j'.castSucc⟩, hall (Fin.last m₀)⟩
    have hfin := haux n le_rfl ⊤
    simp only [BoundedFormula.realize_top, true_and] at hfin
    exact hfin
  dsimp only [FTerm_TU, hTerm_TU, ex_z_in_V, z_in_V, k_TUZ, k_TU]
  rw [realize_iterAll_iff]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_cpxZero, realize_iterEx_iff, realize_varietyFormula, realizeCpx_evalCpxPolyTerm]
  constructor
  · intro H z hz
    rw [mem_rationalImage_iff] at hz
    obtain ⟨T, U, hF0, hh0, hzg⟩ := hz
    have hsub := H (cpxToRealVec (Fin.snoc T U))
    have htu : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) (d + 1) k
        (by dsimp only [d]; omega) = Fin.snoc T U := by
      simpa using (tupleAt_finAppend_right xs (cpxToRealVec (Fin.snoc T U)) (d + 1) 0
        (by dsimp only [d]; omega)).trans (tupleAt_cpxToRealVec (Fin.snoc T U))
    have htu' : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) d k (by omega) = T := by
      ext i
      have hr := congrFun htu i.castSucc
      rw [Fin.snoc_castSucc] at hr
      simpa [tupleAt_def] using hr
    have hfc : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) ltu coeffOff (by omega) =
        tupleAt xs ltu coeffOff (by omega) :=
      tupleAt_finAppend_left _ _ _ _ (by omega)
    have hhc : tupleAt (finAppend xs (cpxToRealVec (Fin.snoc T U))) expsT.length hOff
        (by omega) = tupleAt xs expsT.length hOff (by omega) :=
      tupleAt_finAppend_left _ _ _ _ (by omega)
    rw [htu, htu', hfc, hhc] at hsub
    obtain ⟨zs, hV, heq_g⟩ := hsub ⟨hF0, hh0⟩
    have heq_g' := (hz_eq_realize (cpxToRealVec (Fin.snoc T U)) zs).1 heq_g
    have htu_c := tupleAt_cpxToRealVec (Fin.snoc T U)
    have hw_eq : tupleAt zs n 0 (by omega) = z := by
      ext j
      have h1 := heq_g' j
      have h2 := hzg j
      have hT' : Fin.init (tupleAt (cpxToRealVec (Fin.snoc T U)) (d + 1) 0
          (by dsimp only [d]; omega)) = T := by
        ext i
        have hr := congrFun htu_c i.castSucc
        rwa [Fin.snoc_castSucc] at hr
      have hU' : tupleAt (cpxToRealVec (Fin.snoc T U)) (d + 1) 0
          (by dsimp only [d]; omega) (Fin.last d) = U := by
        have hr := congrFun htu_c (Fin.last d)
        rwa [Fin.snoc_last] at hr
      rw [hT', hU'] at h1
      exact mul_left_cancel₀ hh0 (h1.trans h2.symm)
    have hV' : tupleAt (finAppend (finAppend xs (cpxToRealVec (Fin.snoc T U))) zs) n
        (k + 2 * (d + 1)) (by omega) = tupleAt zs n 0 (by omega) :=
      tupleAt_finAppend_right (finAppend xs (cpxToRealVec (Fin.snoc T U))) zs n 0 (by omega)
    rw [hV', hw_eq] at hV
    exact hV
  · intro Hsub ys ⟨hF0, hh0⟩
    let TU := tupleAt ys (d + 1) 0 (by dsimp only [d]; omega)
    let T := Fin.init TU
    let U := TU (Fin.last d)
    have hsn : Fin.snoc T U = TU := Fin.snoc_init_self TU
    have htu : tupleAt (finAppend xs ys) (d + 1) k (by omega) = TU :=
      tupleAt_finAppend_right xs ys (d + 1) 0 (by dsimp only [d]; omega)
    have htu' : tupleAt (finAppend xs ys) d k (by omega) = T := by
      ext i; simpa [T, TU, tupleAt_def, Fin.init_def] using congrFun htu i.castSucc
    have hfc : tupleAt (finAppend xs ys) ltu coeffOff (by omega) =
        tupleAt xs ltu coeffOff (by omega) :=
      tupleAt_finAppend_left _ _ _ _ (by omega)
    have hhc : tupleAt (finAppend xs ys) expsT.length hOff (by omega) =
        tupleAt xs expsT.length hOff (by omega) :=
      tupleAt_finAppend_left _ _ _ _ (by omega)
    rw [htu, hfc, ← hsn] at hF0
    rw [htu', hhc] at hh0
    have hh0' : MvPolynomial.eval T h ≠ 0 := by simpa [h, compH_def] using hh0
    let z : Fin n → ℂ := fun j ↦ MvPolynomial.eval (Fin.snoc T U) (g j) / MvPolynomial.eval T h
    refine ⟨cpxToRealVec z, ?_, ?_⟩
    · have hzV : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec z)) n
          (k + 2 * (d + 1)) (by omega) = z := by
        simpa using (tupleAt_finAppend_right (finAppend xs ys) (cpxToRealVec z) n 0
          (by omega)).trans (tupleAt_cpxToRealVec z)
      rw [hzV]
      exact Hsub ((mem_rationalImage_iff F h g z).2 ⟨T, U, hF0, hh0', fun j ↦
        mul_div_cancel₀ _ hh0'⟩)
    · refine (hz_eq_realize ys (cpxToRealVec z)).2 fun j ↦ ?_
      have hzc := tupleAt_cpxToRealVec z
      rw [hzc]
      dsimp only [z]
      change MvPolynomial.eval T h *
        (MvPolynomial.eval (Fin.snoc T U) (g j) / MvPolynomial.eval T h) =
        MvPolynomial.eval (Fin.snoc T U) (g j)
      exact mul_div_cancel₀ _ hh0'

private lemma realize_compValid_local {k : ℕ} (xs : Fin k → ℝ) (n : ℕ)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k)
    (hnodup : s.1.Nodup) (hbd : ∀ c ∈ s.1, c < n) :
    let d := s.1.length
    let k_x := k + (2 * n + 1)
    let k_xz := k_x + 2 * d
    let k_xzy := k_xz + 2 * n
    let x₀_W := memClosureCFormula (k := k_x) n coeffOff k s
      (by dsimp only [k_x]; omega) (by dsimp only [k_x]; omega)
    let x₀_T := unitTorusFormula (k := k_x) k n (by dsimp only [k_x]; omega)
    let deltaPos := rLtFormula (k := k_x) rZeroTerm (rVarTerm ⟨k + 2 * n, by omega⟩)
    let z_T := unitTorusFormula (k := k_xz) k_x d (by dsimp only [k_xz]; omega)
    let distLt := rLtFormula (k := k_xz)
      (sumSqCoordProjTerm (k := k_xz) n d k k_x
        (by dsimp only [k_xz, k_x]; omega) (by dsimp only [k_xz]; omega) s.1)
      (rVarTerm ⟨k + 2 * n, by omega⟩)
    let y_W := memClosureCFormula (k := k_xzy) n coeffOff k_xz s
      (by dsimp only [k_xzy, k_xz, k_x]; omega) (by dsimp only [k_xzy]; omega)
    let y_T := unitTorusFormula (k := k_xzy) k_xz n (by dsimp only [k_xzy]; omega)
    let y_proj := projEqCoordProjFormula (k := k_xzy) n d k_xz k_x
      (by dsimp only [k_xzy]; omega) (by dsimp only [k_xzy, k_xz]; omega) s.1
    let ex_y := iterEx (k := k_xz) (m := 2 * n) ((y_W ⊓ y_T) ⊓ y_proj)
    let all_z := iterAll (k := k_x) (m := 2 * d) ((z_T ⊓ distLt).imp ex_y)
    (iterEx (k := k) (m := 2 * n + 1) (((x₀_W ⊓ x₀_T) ⊓ deltaPos) ⊓ all_z)).Realize
        Empty.elim xs ↔
      localTorusDensitySumSqCond (compEmb s hnodup hbd)
        (closure (rationalImage (compF n xs coeffOff s hc) (compH n xs coeffOff s hc)
          (compG n xs coeffOff s hc))) := by
  intro d k_x k_xz k_xzy x₀_W x₀_T deltaPos z_T distLt y_W y_T y_proj ex_y all_z
  let F := compF n xs coeffOff s hc
  let h := compH n xs coeffOff s hc
  let g := compG n xs coeffOff s hc
  let κ := compEmb s hnodup hbd
  dsimp only [all_z, ex_y, y_proj, y_T, y_W, distLt, z_T, deltaPos, x₀_T, x₀_W, k_xzy, k_xz, k_x, d]
  rw [realize_iterEx_iff]
  simp only [BoundedFormula.realize_inf, realize_memClosureCFormula, realize_unitTorusFormula,
    rRealize_lt, rRealize_zero, rRealize_var, realize_iterAll_iff, BoundedFormula.realize_imp,
    realize_sumSqCoordProjTerm _ _ _ _ _ _ _ hbd, realize_iterEx_iff,
    realize_projEqCoordProjFormula _ _ _ _ _ _ _ hbd]
  rw [localTorusDensitySumSqCond_def]
  constructor
  · rintro ⟨ys₀, ⟨⟨hxW, hxT⟩, hε⟩, hallz⟩
    let x₀ := tupleAt ys₀ n 0 (by omega)
    have hx₀_eq : tupleAt (finAppend xs ys₀) n k (by omega) = x₀ :=
      tupleAt_finAppend_right xs ys₀ n 0 (by omega)
    have hc0 : compF n (finAppend xs ys₀) coeffOff s (by omega) = F :=
      compF_finAppend_left _ _ _ _ _ hc
    have hh0 : compH n (finAppend xs ys₀) coeffOff s (by omega) = h :=
      compH_finAppend_left _ _ _ _ _ hc
    have hg0 : compG n (finAppend xs ys₀) coeffOff s (by omega) = g :=
      compG_finAppend_left _ _ _ _ _ hc
    change tupleAt (finAppend xs ys₀) n k (by omega) ∈ closure (rationalImage
      (compF n (finAppend xs ys₀) coeffOff s (by omega))
      (compH n (finAppend xs ys₀) coeffOff s (by omega))
      (compG n (finAppend xs ys₀) coeffOff s (by omega))) at hxW
    rw [hx₀_eq, hc0, hh0, hg0] at hxW
    rw [hx₀_eq] at hxT
    have hε_eq : (finAppend xs ys₀) ⟨k + 2 * n, by omega⟩ = ys₀ ⟨2 * n, by omega⟩ :=
      finAppend_right xs ys₀ ⟨2 * n, by omega⟩
    rw [hε_eq] at hε
    refine ⟨x₀, ⟨hxW, hxT⟩, ys₀ ⟨2 * n, by omega⟩, hε, fun z hzT hzdist ↦ ?_⟩
    obtain ⟨ys_y, ⟨hyW, hyT⟩, hyproj⟩ := hallz (cpxToRealVec z) ⟨by
      have hz_eq' : tupleAt (finAppend (finAppend xs ys₀) (cpxToRealVec z)) s.1.length
          (k + (2 * n + 1)) (by omega) = z := by
        simpa using (tupleAt_finAppend_right (finAppend xs ys₀) (cpxToRealVec z) s.1.length 0
          (by omega)).trans (tupleAt_cpxToRealVec z)
      rwa [hz_eq'], by
      have hleft := tupleAt_finAppend_left (finAppend xs ys₀) (cpxToRealVec z) n k (by omega)
      have hright : tupleAt (finAppend (finAppend xs ys₀) (cpxToRealVec z)) s.1.length
          (k + (2 * n + 1)) (by omega) = z := by
        simpa using (tupleAt_finAppend_right (finAppend xs ys₀) (cpxToRealVec z) s.1.length 0
          (by omega)).trans (tupleAt_cpxToRealVec z)
      have heps : (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ⟨k + 2 * n, by omega⟩ =
          ys₀ ⟨2 * n, by omega⟩ := by
        rw [finAppend_left (finAppend xs ys₀) _ ⟨k + 2 * n, by omega⟩,
          finAppend_right xs ys₀ ⟨2 * n, by omega⟩]
      rw [hleft, hx₀_eq, hright, heps]
      have hκ_apply : ∀ i, compEmb s hnodup hbd i = ⟨s.1[i.1], hbd _ (List.getElem_mem i.2)⟩ :=
        fun _ ↦ rfl
      simpa only [hκ_apply] using hzdist⟩
    let y := tupleAt ys_y n 0 (by omega)
    have hy_eq : tupleAt (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y) n
        (k + (2 * n + 1) + 2 * s.1.length) (by omega) = y :=
      tupleAt_finAppend_right (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y n 0 (by omega)
    have hc1 : compF n (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y)
        coeffOff s (by omega) = F := by
      rw [compF_finAppend_left _ _ _ _ _ (by omega),
        compF_finAppend_left _ _ _ _ _ (by omega),
        compF_finAppend_left _ _ _ _ _ hc]
    have hh1 : compH n (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y)
        coeffOff s (by omega) = h := by
      rw [compH_finAppend_left _ _ _ _ _ (by omega),
        compH_finAppend_left _ _ _ _ _ (by omega),
        compH_finAppend_left _ _ _ _ _ hc]
    have hg1 : compG n (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y)
        coeffOff s (by omega) = g := by
      rw [compG_finAppend_left _ _ _ _ _ (by omega),
        compG_finAppend_left _ _ _ _ _ (by omega),
        compG_finAppend_left _ _ _ _ _ hc]
    change tupleAt (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y) n
        (k + (2 * n + 1) + 2 * s.1.length) (by omega) ∈ closure (rationalImage
      (compF n (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y) coeffOff s
        (by omega))
      (compH n (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y) coeffOff s
        (by omega))
      (compG n (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y) coeffOff s
        (by omega))) at hyW
    rw [hy_eq, hc1, hh1, hg1] at hyW
    rw [hy_eq] at hyT
    refine ⟨y, ⟨hyW, hyT⟩, ?_⟩
    ext i
    have hi := hyproj i
    have hz_eq : tupleAt (finAppend (finAppend (finAppend xs ys₀) (cpxToRealVec z)) ys_y)
        s.1.length (k + (2 * n + 1)) (by omega) = z := by
      rw [tupleAt_finAppend_left _ _ _ _ (by omega)]
      simpa using (tupleAt_finAppend_right (finAppend xs ys₀) (cpxToRealVec z) s.1.length 0
        (by omega)).trans (tupleAt_cpxToRealVec z)
    rw [hy_eq, hz_eq] at hi
    rw [coordProj_apply]
    exact hi
  · rintro ⟨x₀, ⟨hxW, hxT⟩, ε, hε, hallz⟩
    let ys₀ : Fin (2 * n + 1) → ℝ := Fin.snoc (cpxToRealVec x₀) ε
    have hys₀_x : tupleAt ys₀ n 0 (by omega) = x₀ := by
      have hc0 := tupleAt_cpxToRealVec x₀
      ext j
      have hj := congrFun hc0 j
      simp only [tupleAt_def, zero_add] at hj ⊢
      have hj2 := j.2
      have hre : ys₀ ⟨2 * j.1, by omega⟩ = cpxToRealVec x₀ ⟨2 * j.1, by omega⟩ := by
        have hidx : (⟨2 * j.1, by omega⟩ : Fin (2 * n + 1)) =
            Fin.castSucc ⟨2 * j.1, by omega⟩ := rfl
        dsimp only [ys₀]; rw [hidx, Fin.snoc_castSucc]
      have him : ys₀ ⟨2 * j.1 + 1, by omega⟩ = cpxToRealVec x₀ ⟨2 * j.1 + 1, by omega⟩ := by
        have hidx : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n + 1)) =
            Fin.castSucc ⟨2 * j.1 + 1, by omega⟩ := rfl
        dsimp only [ys₀]; rw [hidx, Fin.snoc_castSucc]
      simpa [hre, him] using hj
    have hys₀_eps : ys₀ ⟨2 * n, by omega⟩ = ε := by
      have hidx : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) := rfl
      rw [hidx]; simp [ys₀]
    refine ⟨ys₀, ⟨⟨?_, ?_⟩, ?_⟩, fun ysz ⟨hzT, hzdist⟩ ↦ ?_⟩
    · have hx₀_eq : tupleAt (finAppend xs ys₀) n k (by omega) = x₀ :=
        (tupleAt_finAppend_right xs ys₀ n 0 (by omega)).trans hys₀_x
      change tupleAt (finAppend xs ys₀) n k (by omega) ∈ closure (rationalImage
        (compF n (finAppend xs ys₀) coeffOff s (by omega))
        (compH n (finAppend xs ys₀) coeffOff s (by omega))
        (compG n (finAppend xs ys₀) coeffOff s (by omega)))
      rw [hx₀_eq, compF_finAppend_left, compH_finAppend_left, compG_finAppend_left]
      exact hxW
    · have hx₀_eq : tupleAt (finAppend xs ys₀) n k (by omega) = x₀ :=
        (tupleAt_finAppend_right xs ys₀ n 0 (by omega)).trans hys₀_x
      rwa [hx₀_eq]
    · rwa [finAppend_right xs ys₀ ⟨2 * n, by omega⟩, hys₀_eps]
    · let z := tupleAt ysz s.1.length 0 (by omega)
      have hz_eq : tupleAt (finAppend (finAppend xs ys₀) ysz) s.1.length (k + (2 * n + 1))
          (by omega) = z :=
        tupleAt_finAppend_right (finAppend xs ys₀) ysz s.1.length 0 (by omega)
      have hx₀_eq : tupleAt (finAppend (finAppend xs ys₀) ysz) n k (by omega) = x₀ := by
        rw [tupleAt_finAppend_left _ _ _ _ (by omega)]
        exact (tupleAt_finAppend_right xs ys₀ n 0 (by omega)).trans hys₀_x
      have heps : (finAppend (finAppend xs ys₀) ysz) ⟨k + 2 * n, by omega⟩ = ε := by
        rw [finAppend_left (finAppend xs ys₀) _ ⟨k + 2 * n, by omega⟩,
          finAppend_right xs ys₀ ⟨2 * n, by omega⟩, hys₀_eps]
      rw [hz_eq] at hzT
      rw [hz_eq, hx₀_eq, heps] at hzdist
      obtain ⟨y, ⟨hyW, hyT⟩, hyproj⟩ := hallz z hzT hzdist
      refine ⟨cpxToRealVec y, ⟨?_, ?_⟩, ?_⟩
      · have hy_eq : tupleAt (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)) n
            (k + (2 * n + 1) + 2 * s.1.length) (by omega) = y := by
          simpa using (tupleAt_finAppend_right (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)
            n 0 (by omega)).trans (tupleAt_cpxToRealVec y)
        change tupleAt (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)) n
            (k + (2 * n + 1) + 2 * s.1.length) (by omega) ∈ closure (rationalImage
          (compF n (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)) coeffOff s
            (by omega))
          (compH n (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)) coeffOff s
            (by omega))
          (compG n (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)) coeffOff s
            (by omega)))
        rw [hy_eq,
          compF_finAppend_left _ _ _ _ _ (by omega),
          compF_finAppend_left _ _ _ _ _ (by omega),
          compF_finAppend_left _ _ _ _ _ hc,
          compH_finAppend_left _ _ _ _ _ (by omega),
          compH_finAppend_left _ _ _ _ _ (by omega),
          compH_finAppend_left _ _ _ _ _ hc,
          compG_finAppend_left _ _ _ _ _ (by omega),
          compG_finAppend_left _ _ _ _ _ (by omega),
          compG_finAppend_left _ _ _ _ _ hc]
        exact hyW
      · have hy_eq : tupleAt (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)) n
            (k + (2 * n + 1) + 2 * s.1.length) (by omega) = y := by
          simpa using (tupleAt_finAppend_right (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)
            n 0 (by omega)).trans (tupleAt_cpxToRealVec y)
        rwa [hy_eq]
      · intro i
        have hy_eq : tupleAt (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)) n
            (k + (2 * n + 1) + 2 * s.1.length) (by omega) = y := by
          simpa using (tupleAt_finAppend_right (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y)
            n 0 (by omega)).trans (tupleAt_cpxToRealVec y)
        have hz_eq' : tupleAt (finAppend (finAppend (finAppend xs ys₀) ysz) (cpxToRealVec y))
            s.1.length (k + (2 * n + 1)) (by omega) = z := by
          rw [tupleAt_finAppend_left _ _ _ _ (by omega)]; exact hz_eq
        rw [hy_eq, hz_eq']
        have hp := congrFun hyproj i
        rwa [coordProj_apply] at hp

lemma realize_compValidFormula {k : ℕ} (xs : Fin k → ℝ) (n : ℕ) (P : List QIPoly)
    (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k)
    (hvalid : validCompSpecBool n s = true) :
    let hvs := (validCompSpecBool_iff n s).1 hvalid
    let F := compF n xs coeffOff s hc
    let h := compH n xs coeffOff s hc
    let g := compG n xs coeffOff s hc
    let κ := compEmb s hvs.1 hvs.2.1
    (compValidFormula n P coeffOff s hc).Realize Empty.elim xs ↔
      h ≠ 0 ∧
      (∀ T : Fin s.1.length → ℂ, MvPolynomial.eval T h ≠ 0 →
        MvPolynomial.eval T ((finLastEquiv s.1.length ℂ F).coeff s.2.2) ≠ 0) ∧
      Irreducible F ∧
      (∀ i : Fin s.1.length, ∀ (T : Fin s.1.length → ℂ) (U : ℂ),
        MvPolynomial.eval (Fin.snoc T U) (g (κ i)) = MvPolynomial.eval T h * T i) ∧
      rationalImage F h g ⊆ varietyOfQISystem n P ∧
      localTorusDensitySumSqCond κ (closure (rationalImage F h g)) := by
  intro hvs F h g κ
  rcases hvs with ⟨hnodup, hbd, hm1, hmD⟩
  have h1 := realize_compValid_nonzero xs n coeffOff s hc
  have h2 := realize_compValid_lead xs n coeffOff s hc
  have h3 := realize_compValid_coord xs n coeffOff s hc hnodup hbd
  have h4 := realize_compValid_subset xs n P coeffOff s hc
  have h5 := realize_compValid_local xs n coeffOff s hc hnodup hbd
  dsimp only at h1 h2 h3 h4 h5
  rw [compValidFormula_def]
  dsimp only
  simp only [BoundedFormula.realize_inf]
  rw [h1, h2, h3, h4, h5]
  constructor
  · rintro ⟨⟨⟨⟨⟨hh0, hlead0⟩, hF⟩, hg⟩, hsub⟩, hloc⟩
    have hirr := realize_compValid_irred xs n coeffOff s hc hm1 hmD hh0 hlead0
    dsimp only at hirr
    exact ⟨hh0, hlead0, hirr.1 hF, hg, hsub, hloc⟩
  · rintro ⟨hh0, hlead0, hF, hg, hsub, hloc⟩
    have hirr := realize_compValid_irred xs n coeffOff s hc hm1 hmD hh0 hlead0
    dsimp only at hirr
    exact ⟨⟨⟨⟨⟨hh0, hlead0⟩, hirr.2 hF⟩, hg⟩, hsub⟩, hloc⟩

end GeneralComponentSemantics

end Papers.arxiv_2409_12867

end
