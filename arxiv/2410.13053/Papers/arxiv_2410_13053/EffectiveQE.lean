module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.TarskiQuery

import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.RealClosed.Sampling
import TauCeti.Algebra.Polynomial.RealClosed.Sign

/-!
# Effective Quantifier Elimination and Decidability of `Th(ℝ, +, ·, <, 0, 1)`

This module constructs a computable quantifier elimination procedure `elimQuantifiers` for
`langOR` (`FirstOrder.Language.ring.sum FirstOrder.Language.order`) over `ℝ` and a computable
decision procedure `decideThR0` for `langOR.Sentence`.

## Main definitions

* `Papers.arxiv_2410_13053.collectPolysQF`: collects atomic integer polynomials from a QF formula.
* `Papers.arxiv_2410_13053.elimOneQuantifier`: eliminates one existential quantifier from a QF
  formula.
* `Papers.arxiv_2410_13053.elimQuantifiers`: full computable quantifier elimination on
  `langOR.Formula (Fin n)`.
* `Papers.arxiv_2410_13053.decideThR0`: computable decision procedure for `langOR.Sentence`.

## Main results

* `Papers.arxiv_2410_13053.realizeOR_elimQuantifiers`: semantic soundness of
  `elimQuantifiers`, together with `isQF_elimQuantifiers`.
* `Papers.arxiv_2410_13053.decideThR0_eq_true_iff`: soundness and completeness of
  `decideThR0`.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial

public section

/-! ### Collecting atomic polynomials and evaluating QF formulas on sign profiles -/

/-- Eliminate `Fin 0` from `langOR.Term (Fin n ⊕ Fin 0)`. -/
def termElimZero {n : ℕ} (t : langOR.Term (Fin n ⊕ Fin 0)) : langOR.Term (Fin n) :=
  t.relabel (Sum.elim id Fin.elim0)

private theorem realizeTermOR_termElimZero {n : ℕ} (t : langOR.Term (Fin n ⊕ Fin 0))
    (v : Fin n → ℝ) (xs : Fin 0 → ℝ) :
    RealizeTermOR (termElimZero t) v = RealizeTermOR t (Sum.elim v xs) := by
  rw [termElimZero, realizeTermOR_relabel]
  congr 1
  ext s
  cases s with
  | inl i => rfl
  | inr j => exact Fin.elim0 j

/-- Collect all atomic integer polynomials appearing in a QF formula `φ : langOR.Formula (Fin n)`.
-/
def collectPolysQF {n : ℕ} : langOR.Formula (Fin n) → List (IPoly n)
  | BoundedFormula.falsum => []
  | BoundedFormula.equal t₁ t₂ =>
    [ipSub (termToIPoly (termElimZero t₁)) (termToIPoly (termElimZero t₂))]
  | BoundedFormula.rel r ts =>
    match r with
    | Sum.inl r0 => Empty.elim r0
    | Sum.inr r1 =>
      match r1 with
      | FirstOrder.Language.orderRel.le =>
        [ipSub (termToIPoly (termElimZero (ts 1))) (termToIPoly (termElimZero (ts 0)))]
  | BoundedFormula.imp φ ψ => collectPolysQF φ ++ collectPolysQF ψ
  | BoundedFormula.all _ => []

/-- Evaluate a QF formula `φ : langOR.Formula (Fin n)` given a sign oracle on `IPoly n`. -/
def evalQFOnSignMap {n : ℕ} (val : IPoly n → SignType) : langOR.Formula (Fin n) → Bool
  | BoundedFormula.falsum => false
  | BoundedFormula.equal t₁ t₂ =>
    val (ipSub (termToIPoly (termElimZero t₁)) (termToIPoly (termElimZero t₂))) == SignType.zero
  | BoundedFormula.rel r ts =>
    match r with
    | Sum.inl r0 => Empty.elim r0
    | Sum.inr r1 =>
      match r1 with
      | FirstOrder.Language.orderRel.le =>
        val (ipSub (termToIPoly (termElimZero (ts 1))) (termToIPoly (termElimZero (ts 0)))) !=
          SignType.neg
  | BoundedFormula.imp φ ψ => (!evalQFOnSignMap val φ) || evalQFOnSignMap val ψ
  | BoundedFormula.all _ => false

/-- Soundness of `evalQFOnSignMap` on quantifier-free formulas. -/
theorem evalQFOnSignMap_eq_true_iff {n : ℕ} :
    ∀ {φ : langOR.Formula (Fin n)}, φ.IsQF →
      ∀ (val : IPoly n → SignType) (v : Fin n → ℝ),
        (∀ p ∈ collectPolysQF φ, val p = SignType.sign (ipEvalR p v)) →
        (evalQFOnSignMap val φ = true ↔ RealizeOR φ v)
  | BoundedFormula.falsum, _, _, v, _ => by
    rw [evalQFOnSignMap, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_falsum]
    simp
  | BoundedFormula.equal t₁ t₂, _, val, v, hval => by
    have h1 := hval (ipSub (termToIPoly (termElimZero t₁)) (termToIPoly (termElimZero t₂)))
      (by simp [collectPolysQF])
    have hev : ipEvalR (ipSub (termToIPoly (termElimZero t₁)) (termToIPoly (termElimZero t₂))) v =
        RealizeTermOR t₁ (Sum.elim v default) - RealizeTermOR t₂ (Sum.elim v default) := by
      rw [ipEvalR_sub, ipEvalR_termToIPoly, ipEvalR_termToIPoly, realizeTermOR_termElimZero,
        realizeTermOR_termElimZero]
    rw [evalQFOnSignMap, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_equal, beq_iff_eq, h1,
      hev]
    change SignType.sign _ = 0 ↔ _
    rw [sign_eq_zero_iff, sub_eq_zero]
  | BoundedFormula.rel r ts, _, val, v, hval => by
    cases r with
    | inl r0 => exact Empty.elim r0
    | inr r1 =>
      cases r1 with
      | le =>
        have h1 := hval
          (ipSub (termToIPoly (termElimZero (ts 1))) (termToIPoly (termElimZero (ts 0))))
          (by simp [collectPolysQF])
        have hev : ipEvalR (ipSub (termToIPoly (termElimZero (ts 1)))
            (termToIPoly (termElimZero (ts 0)))) v =
            RealizeTermOR (ts 1) (Sum.elim v default) -
              RealizeTermOR (ts 0) (Sum.elim v default) := by
          rw [ipEvalR_sub, ipEvalR_termToIPoly, ipEvalR_termToIPoly, realizeTermOR_termElimZero,
            realizeTermOR_termElimZero]
        rw [evalQFOnSignMap, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_rel_le, bne_iff_ne,
          ne_eq, h1, hev]
        change ¬ (SignType.sign _ = -1) ↔ _
        rw [sign_eq_neg_one_iff, sub_lt_zero, not_lt]
  | BoundedFormula.imp φ₁ φ₂, hφ, val, v, hval => by
    cases hφ with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ =>
      rw [evalQFOnSignMap, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_imp]
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      have h1 := evalQFOnSignMap_eq_true_iff h₁ val v fun p hp ↦
        hval p (by simp [collectPolysQF, hp])
      have h2 := evalQFOnSignMap_eq_true_iff h₂ val v fun p hp ↦
        hval p (by simp [collectPolysQF, hp])
      rw [realizeOR_iff_realizeBoundedOR] at h1 h2
      cases hval1 : evalQFOnSignMap val φ₁ <;> simp_all
  | BoundedFormula.all _, hφ, _, _, _ => by
    cases hφ with
    | of_isAtomic ha => cases ha

/-- Lookup the assigned sign of `p` in `(Qs, σ)`. -/
def lookupSign {n : ℕ} (Qs : List (IPoly n)) (σ : Fin Qs.length → SignType) (p : IPoly n) :
    SignType :=
  match (List.finRange Qs.length).find? (fun j ↦ @decide (Qs.get j = p) (decEqIPoly _ _)) with
  | some j => σ j
  | none => SignType.zero

private theorem lookupSign_eq {n : ℕ} (Qs : List (IPoly n)) (σ : Fin Qs.length → SignType)
    (y : Fin n → ℝ) (hσ : ∀ j : Fin Qs.length, SignType.sign (ipEvalR (Qs.get j) y) = σ j)
    {p : IPoly n} (hp : p ∈ Qs) :
    lookupSign Qs σ p = SignType.sign (ipEvalR p y) := by
  unfold lookupSign
  cases hfind :
      (List.finRange Qs.length).find? (fun j ↦ @decide (Qs.get j = p) (decEqIPoly _ _)) with
  | some j =>
    have hj := List.find?_some hfind
    simp only [decide_eq_true_eq] at hj
    dsimp only
    rw [← hσ j, hj]
  | none =>
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    have hnone := List.find?_eq_none.mp hfind j (List.mem_finRange j)
    simp at hnone

/-! ### Computable single-quantifier elimination -/

/-- All possible exact degree profiles for a list of univariate polynomials `Qs`:
`none` represents the identically zero polynomial, `some d` (`d < upLen q`) represents exact
degree `d`. -/
def allDegProfiles {n : ℕ} : List (IPoly (n + 1)) → List (List (Option ℕ))
  | [] => [ [] ]
  | q :: qs =>
    let choices : List (Option ℕ) := none :: (List.range (upLen q)).map some
    choices.flatMap fun c ↦ (allDegProfiles qs).map fun rest ↦ c :: rest

/-- Formula asserting a single polynomial `q : IPoly (n + 1)` has degree profile `deg : Option ℕ`.
-/
def polyDegFormula {n : ℕ} (q : IPoly (n + 1)) : Option ℕ → langOR.Formula (Fin n)
  | none =>
    orAndList ((List.range (upLen q)).map fun k ↦ ipSignFormula (upCoeff q k) SignType.zero)
  | some d =>
    orAnd
      (orNot (ipSignFormula (upCoeff q d) SignType.zero))
      (orAndList (((List.range (upLen q)).filter fun k ↦ d < k).map fun k ↦
        ipSignFormula (upCoeff q k) SignType.zero))

private theorem isQF_polyDegFormula {n : ℕ} (q : IPoly (n + 1)) (deg : Option ℕ) :
    (polyDegFormula q deg).IsQF := by
  cases deg with
  | none =>
    refine isQF_orAndList fun φ hφ ↦ ?_
    simp only [List.mem_map] at hφ
    obtain ⟨k, _, rfl⟩ := hφ
    exact isQF_ipSignFormula _ _
  | some d =>
    refine isQF_orAnd (isQF_orNot (isQF_ipSignFormula _ _)) (isQF_orAndList fun φ hφ ↦ ?_)
    simp only [List.mem_map] at hφ
    obtain ⟨k, _, rfl⟩ := hφ
    exact isQF_ipSignFormula _ _

private theorem realizeOR_polyDegFormula_none {n : ℕ} (q : IPoly (n + 1)) (y : Fin n → ℝ) :
    RealizeOR (polyDegFormula q none) y ↔
      (upToPoly q).map (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom = 0 := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  have hcoeff : ∀ k, ((upToPoly q).map φ).coeff k = ipEvalR (upCoeff q k) y := fun k ↦ by
    rw [Polynomial.coeff_map, coeff_upToPoly]
    change MvPolynomial.aeval y (ipToMvPoly (upCoeff q k)) = _
    exact (ipEvalR_eq_aeval _ _).symm
  have hsign0 : ∀ t : ℝ, SignType.sign t = SignType.zero ↔ t = 0 := fun t ↦ by
    change SignType.sign t = 0 ↔ t = 0
    exact sign_eq_zero_iff
  simp only [polyDegFormula, realizeOR_orAndList, List.mem_map, List.mem_range]
  constructor
  · intro h
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    change ((upToPoly q).map φ).coeff k = 0
    rw [hcoeff]
    by_cases hk : k < upLen q
    · have h1 := h _ ⟨k, hk, rfl⟩
      simpa [hsign0] using h1
    · rw [upCoeff_eq_zero_of_ge q (by omega), ipEvalR_zero]
  · intro h0
    rintro _ ⟨k, _, rfl⟩
    have hc : ((upToPoly q).map φ).coeff k = 0 := by simp [h0]
    rw [hcoeff] at hc
    simp [hc]

private theorem realizeOR_polyDegFormula_some {n : ℕ} (q : IPoly (n + 1)) (d : ℕ)
    (y : Fin n → ℝ) :
    RealizeOR (polyDegFormula q (some d)) y ↔
      (upToPoly q).map (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom ≠ 0 ∧
        ((upToPoly q).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).natDegree = d := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  have hcoeff : ∀ k, ((upToPoly q).map φ).coeff k = ipEvalR (upCoeff q k) y := fun k ↦ by
    rw [Polynomial.coeff_map, coeff_upToPoly]
    change MvPolynomial.aeval y (ipToMvPoly (upCoeff q k)) = _
    exact (ipEvalR_eq_aeval _ _).symm
  have hsign0 : ∀ t : ℝ, SignType.sign t = SignType.zero ↔ t = 0 := fun t ↦ by
    change SignType.sign t = 0 ↔ t = 0
    exact sign_eq_zero_iff
  simp only [polyDegFormula, realizeOR_orAnd, realizeOR_orNot, realizeOR_orAndList, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, hhi⟩
    have hcd : ((upToPoly q).map φ).coeff d ≠ 0 := by
      rw [hcoeff]
      simpa [hsign0] using hne
    have hgt : ∀ k, d < k → ((upToPoly q).map φ).coeff k = 0 := by
      intro k hk
      rw [hcoeff]
      by_cases hkl : k < upLen q
      · have h1 := hhi _ ⟨k, ⟨hkl, hk⟩, rfl⟩
        simpa [hsign0] using h1
      · rw [upCoeff_eq_zero_of_ge q (by omega), ipEvalR_zero]
    refine ⟨fun h0 ↦ hcd (by simp [h0]), le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
      (Polynomial.le_natDegree_of_ne_zero hcd)⟩
  · rintro ⟨hne0, hdeg⟩
    refine ⟨?_, ?_⟩
    · have hcd : ((upToPoly q).map φ).coeff d ≠ 0 := by
        rw [← hdeg, ← Polynomial.leadingCoeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hne0
      rw [hcoeff] at hcd
      simpa [hsign0] using hcd
    · rintro _ ⟨k, ⟨_, hdk⟩, rfl⟩
      have hc : ((upToPoly q).map φ).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcoeff] at hc
      simp [hc]

/-- Conjunction of degree-profile formulas for a list `Qs` and profile `degs`. -/
def degProfileFormula {n : ℕ} (Qs : List (IPoly (n + 1))) (degs : List (Option ℕ)) :
    langOR.Formula (Fin n) :=
  orAndList ((Qs.zip degs).map fun (q, deg) ↦ polyDegFormula q deg)

private theorem isQF_degProfileFormula {n : ℕ} (Qs : List (IPoly (n + 1)))
    (degs : List (Option ℕ)) : (degProfileFormula Qs degs).IsQF := by
  refine isQF_orAndList fun φ hφ ↦ ?_
  simp only [List.mem_map] at hφ
  obtain ⟨⟨q, deg⟩, _, rfl⟩ := hφ
  exact isQF_polyDegFormula q deg

/-- Product of all nonzero truncated polynomials in `(Qs, degs)` and its exact formal degree. -/
def stratumProd {n : ℕ} : List (IPoly (n + 1)) → List (Option ℕ) → IPoly (n + 1) × ℕ
  | [], _ => (ipOne (n + 1), 0)
  | _, [] => (ipOne (n + 1), 0)
  | _ :: qs, none :: ds => stratumProd qs ds
  | q :: qs, some d :: ds =>
    let (p, D) := stratumProd qs ds
    (ipMul (upTake q (d + 1)) p, d + D)

/-- Formula asserting `σ` matches the sign vector of `(Qs, degs)` at `+∞`. -/
def atTopSignFormula {n : ℕ} (Qs : List (IPoly (n + 1))) (degs : List (Option ℕ))
    (σ : Fin Qs.length → SignType) : langOR.Formula (Fin n) :=
  orAndList ((List.finRange Qs.length).map fun j ↦
    match degs[j.val]? with
    | some (some d) => ipSignFormula (upCoeff (Qs.get j) d) (σ j)
    | _ => if σ j = 0 then orTop else orBot)

/-- Formula asserting `σ` matches the sign vector of `(Qs, degs)` at `-∞`. -/
def atBotSignFormula {n : ℕ} (Qs : List (IPoly (n + 1))) (degs : List (Option ℕ))
    (σ : Fin Qs.length → SignType) : langOR.Formula (Fin n) :=
  orAndList ((List.finRange Qs.length).map fun j ↦
    match degs[j.val]? with
    | some (some d) =>
      let lc := upCoeff (Qs.get j) d
      ipSignFormula (if d % 2 = 0 then lc else ipNeg lc) (σ j)
    | _ => if σ j = 0 then orTop else orBot)

private theorem isQF_atTopSignFormula {n : ℕ} (Qs : List (IPoly (n + 1)))
    (degs : List (Option ℕ)) (σ : Fin Qs.length → SignType) :
    (atTopSignFormula Qs degs σ).IsQF := by
  refine isQF_orAndList fun φ hφ ↦ ?_
  simp only [List.mem_map] at hφ
  obtain ⟨j, _, rfl⟩ := hφ
  cases degs[j.val]? with
  | none => split_ifs <;> [exact isQF_orTop; exact isQF_orBot]
  | some deg =>
    cases deg with
    | none => split_ifs <;> [exact isQF_orTop; exact isQF_orBot]
    | some d => exact isQF_ipSignFormula _ _

private theorem isQF_atBotSignFormula {n : ℕ} (Qs : List (IPoly (n + 1)))
    (degs : List (Option ℕ)) (σ : Fin Qs.length → SignType) :
    (atBotSignFormula Qs degs σ).IsQF := by
  refine isQF_orAndList fun φ hφ ↦ ?_
  simp only [List.mem_map] at hφ
  obtain ⟨j, _, rfl⟩ := hφ
  cases degs[j.val]? with
  | none => split_ifs <;> [exact isQF_orTop; exact isQF_orBot]
  | some deg =>
    cases deg with
    | none => split_ifs <;> [exact isQF_orTop; exact isQF_orBot]
    | some d => exact isQF_ipSignFormula _ _

/-- Computable elimination of a single existential quantifier on coordinate `0` of a QF formula. -/
def elimOneQuantifier {n : ℕ} (φ : langOR.Formula (Fin (n + 1))) : langOR.Formula (Fin n) :=
  let Qs := collectPolysQF φ
  let validSigs := (allSignFuns Qs.length).filter fun σ ↦
    evalQFOnSignMap (lookupSign Qs σ) φ
  orOrList ((allDegProfiles Qs).map fun degs ↦
    let (P, D) := stratumProd Qs degs
    let sigDisj := orOrList (validSigs.map fun σ ↦
      orOr (atTopSignFormula Qs degs σ)
        (orOr (atBotSignFormula Qs degs σ)
          (orOr (if 1 ≤ D then existsRootWithSignsDeg P D Qs σ else orBot)
            (if 2 ≤ D then existsRootWithSignsDeg (upDeriv P) (D - 1) Qs σ else orBot))))
    orAnd (degProfileFormula Qs degs) sigDisj)

/-- `elimOneQuantifier` always produces a quantifier-free formula. -/
theorem isQF_elimOneQuantifier {n : ℕ} (φ : langOR.Formula (Fin (n + 1))) :
    (elimOneQuantifier φ).IsQF := by
  unfold elimOneQuantifier
  refine isQF_orOrList fun ψ hψ ↦ ?_
  simp only [List.mem_map] at hψ
  obtain ⟨degs, _, rfl⟩ := hψ
  refine isQF_orAnd (isQF_degProfileFormula _ _) (isQF_orOrList fun χ hχ ↦ ?_)
  simp only [List.mem_map] at hχ
  obtain ⟨σ, _, rfl⟩ := hχ
  refine isQF_orOr (isQF_atTopSignFormula _ _ _)
    (isQF_orOr (isQF_atBotSignFormula _ _ _)
      (isQF_orOr (by split_ifs <;> [exact isQF_existsRootWithSignsDeg _ _ _ _; exact isQF_orBot])
        (by split_ifs <;> [exact isQF_existsRootWithSignsDeg _ _ _ _; exact isQF_orBot])))

private theorem exists_mem_allDegProfiles {n : ℕ} (Qs : List (IPoly (n + 1))) (y : Fin n → ℝ) :
    ∃ degs ∈ allDegProfiles Qs, RealizeOR (degProfileFormula Qs degs) y := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  induction Qs with
  | nil => exact ⟨[], by simp [allDegProfiles], by simp [degProfileFormula]⟩
  | cons q qs ih =>
    obtain ⟨degs, hdegs_mem, hdegs_sat⟩ := ih
    by_cases hq0 : (upToPoly q).map φ = 0
    · refine ⟨none :: degs, ?_, ?_⟩
      · simp only [allDegProfiles, List.mem_flatMap, List.mem_map]
        exact ⟨none, by simp, degs, hdegs_mem, rfl⟩
      · simp only [degProfileFormula, List.zip_cons_cons, List.map_cons, realizeOR_orAndList,
          List.mem_cons, forall_eq_or_imp]
        refine ⟨(realizeOR_polyDegFormula_none q y).mpr hq0, ?_⟩
        simpa [degProfileFormula, realizeOR_orAndList] using hdegs_sat
    · set d := ((upToPoly q).map φ).natDegree
      have hdl : d < upLen q := by
        by_contra hge
        have hc : ((upToPoly q).map φ).coeff d = 0 := by
          rw [Polynomial.coeff_map, coeff_upToPoly, upCoeff_eq_zero_of_ge q (by omega),
            ipToMvPoly_zero, map_zero]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0 hc
      refine ⟨some d :: degs, ?_, ?_⟩
      · simp only [allDegProfiles, List.mem_flatMap, List.mem_map]
        exact ⟨some d, by simp [hdl], degs, hdegs_mem, rfl⟩
      · simp only [degProfileFormula, List.zip_cons_cons, List.map_cons, realizeOR_orAndList,
          List.mem_cons, forall_eq_or_imp]
        refine ⟨(realizeOR_polyDegFormula_some q d y).mpr ⟨hq0, rfl⟩, ?_⟩
        simpa [degProfileFormula, realizeOR_orAndList] using hdegs_sat

private theorem degProfile_valid_and_props {n : ℕ} (Qs : List (IPoly (n + 1)))
    (degs : List (Option ℕ)) (hmem : degs ∈ allDegProfiles Qs) (y : Fin n → ℝ)
    (hsat : RealizeOR (degProfileFormula Qs degs) y) :
    degs.length = Qs.length ∧
      (∀ j : Fin Qs.length,
        match degs[j.val]? with
        | some none =>
          (upToPoly (Qs.get j)).map
            (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom = 0
        | some (some d) =>
          (upToPoly (Qs.get j)).map
              (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom ≠ 0 ∧
            ((upToPoly (Qs.get j)).map
              (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).natDegree = d
        | none => False) ∧
      let (P, D) := stratumProd Qs degs
      let φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
        (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
      ((upToPoly P).map φ ≠ 0 ∧
        ((upToPoly P).map φ).natDegree = D ∧
        ipEvalR (upCoeff P D) y ≠ 0 ∧
        (∀ k, D < k → ipEvalR (upCoeff P k) y = 0) ∧
        (∀ j : Fin Qs.length,
          (upToPoly (Qs.get j)).map φ ≠ 0 →
            (upToPoly (Qs.get j)).map φ ∣ (upToPoly P).map φ)) := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  induction Qs generalizing degs with
  | nil =>
    simp only [allDegProfiles, List.mem_singleton] at hmem
    subst hmem
    refine ⟨rfl, fun j ↦ Fin.elim0 j, ?_⟩
    simp only [stratumProd]
    have h1 : (upToPoly (ipOne (n + 1))).map φ = 1 := by
      rw [upToPoly_one, Polynomial.map_one]
    refine ⟨by rw [h1]; exact one_ne_zero, by rw [h1, Polynomial.natDegree_one], ?_, ?_,
      fun j ↦ Fin.elim0 j⟩
    · rw [upCoeff_ipOne_zero, ipEvalR_one]
      exact one_ne_zero
    · intro k hk
      have hk0 : k ≠ 0 := by omega
      have hc : ((upToPoly (ipOne (n + 1))).map φ).coeff k = 0 := by
        rw [h1, Polynomial.coeff_one]
        simp [hk0]
      rw [Polynomial.coeff_map, coeff_upToPoly] at hc
      change MvPolynomial.aeval y (ipToMvPoly (upCoeff (ipOne (n + 1)) k)) = 0 at hc
      rwa [← ipEvalR_eq_aeval] at hc
  | cons q qs ih =>
    simp only [allDegProfiles, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.mem_range] at hmem
    obtain ⟨c, hc_mem, ds, hds_mem, rfl⟩ := hmem
    simp only [degProfileFormula, List.zip_cons_cons, List.map_cons, realizeOR_orAndList,
      List.mem_cons, forall_eq_or_imp] at hsat
    have hih := ih ds hds_mem (by simpa [degProfileFormula, realizeOR_orAndList] using hsat.2)
    rcases hih with ⟨hlen_ds, hprops_ds, hprod_ds⟩
    rcases hc_mem with rfl | ⟨d, _, rfl⟩
    · have hq0 : (upToPoly q).map φ = 0 := (realizeOR_polyDegFormula_none q y).mp hsat.1
      refine ⟨by simp [hlen_ds], ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact hq0
        | succ j' => exact hprops_ds j'
      · simp only [stratumProd]
        rcases hprod_ds with ⟨hPne, hPdeg, hPlc, hPhi, hPdvd⟩
        refine ⟨hPne, hPdeg, hPlc, hPhi, fun j hne ↦ ?_⟩
        cases j using Fin.cases with
        | zero => exact absurd hq0 hne
        | succ j' => exact hPdvd j' hne
    · have hqd : (upToPoly q).map φ ≠ 0 ∧ ((upToPoly q).map φ).natDegree = d :=
        (realizeOR_polyDegFormula_some q d y).mp hsat.1
      have hqtake : (upToPoly (upTake q (d + 1))).map φ = (upToPoly q).map φ := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
        rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_upTake]
        split_ifs with hk
        · rfl
        · rw [map_zero]
          have hc0 : ((upToPoly q).map φ).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hqd.2]; omega)
          rw [Polynomial.coeff_map] at hc0
          exact hc0.symm
      refine ⟨by simp [hlen_ds], ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact hqd
        | succ j' => exact hprops_ds j'
      · simp only [stratumProd]
        rcases hprod_ds with ⟨hPne, hPdeg, hPlc, hPhi, hPdvd⟩
        set P := (stratumProd qs ds).1
        set D := (stratumProd qs ds).2
        have hmul : (upToPoly (ipMul (upTake q (d + 1)) P)).map φ =
            (upToPoly q).map φ * (upToPoly P).map φ := by
          rw [upToPoly_mul, Polynomial.map_mul, hqtake]
        have hne : (upToPoly (ipMul (upTake q (d + 1)) P)).map φ ≠ 0 := by
          rw [hmul]
          exact mul_ne_zero hqd.1 hPne
        have hdeg : ((upToPoly (ipMul (upTake q (d + 1)) P)).map φ).natDegree = d + D := by
          rw [hmul, Polynomial.natDegree_mul hqd.1 hPne, hqd.2, hPdeg]
        refine ⟨hne, hdeg, ?_, ?_, fun j hne_j ↦ ?_⟩
        · have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
          rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map, coeff_upToPoly] at hlc
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff _ (d + D))) ≠ 0 at hlc
          rwa [← ipEvalR_eq_aeval] at hlc
        · intro k hk
          have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (p :=
            (upToPoly (ipMul (upTake q (d + 1)) P)).map φ) (by rw [hdeg]; omega)
          rw [Polynomial.coeff_map, coeff_upToPoly] at hc
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff _ k)) = 0 at hc
          rwa [← ipEvalR_eq_aeval] at hc
        · rw [hmul]
          cases j using Fin.cases with
          | zero => exact dvd_mul_right _ _
          | succ j' => exact dvd_mul_of_dvd_right (hPdvd j' hne_j) _

private theorem realizeOR_atTopSignFormula {n : ℕ} (Qs : List (IPoly (n + 1)))
    (degs : List (Option ℕ)) (σ : Fin Qs.length → SignType) (y : Fin n → ℝ)
    (hprops : ∀ j : Fin Qs.length,
      match degs[j.val]? with
      | some none =>
        (upToPoly (Qs.get j)).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom = 0
      | some (some d) =>
        (upToPoly (Qs.get j)).map
            (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom ≠ 0 ∧
          ((upToPoly (Qs.get j)).map
            (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).natDegree = d
      | none => False) :
    RealizeOR (atTopSignFormula Qs degs σ) y ↔
      ∀ j : Fin Qs.length,
        SignType.sign (((upToPoly (Qs.get j)).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).leadingCoeff) =
          σ j := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  simp only [atTopSignFormula, realizeOR_orAndList, List.mem_map]
  constructor
  · intro h j
    have h1 := h _ ⟨j, List.mem_finRange j, rfl⟩
    have hj := hprops j
    cases hdj : degs[j.val]? with
    | none => rw [hdj] at hj; exact False.elim hj
    | some deg =>
      rw [hdj] at h1 hj
      cases deg with
      | none =>
        rw [hj, Polynomial.leadingCoeff_zero, sign_zero]
        by_cases hσ0 : σ j = 0
        · exact hσ0.symm
        · simp [hσ0] at h1
      | some d =>
        have hlc : ((upToPoly (Qs.get j)).map φ).leadingCoeff =
            ipEvalR (upCoeff (Qs.get j) d) y := by
          rw [Polynomial.leadingCoeff, hj.2, Polynomial.coeff_map, coeff_upToPoly]
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff (Qs.get j) d)) = _
          exact (ipEvalR_eq_aeval _ _).symm
        rw [hlc]
        simpa using h1
  · rintro h _ ⟨j, _, rfl⟩
    have h1 := h j
    have hj := hprops j
    cases hdj : degs[j.val]? with
    | none => rw [hdj] at hj; exact False.elim hj
    | some deg =>
      rw [hdj] at hj
      cases deg with
      | none =>
        rw [hj, Polynomial.leadingCoeff_zero, sign_zero] at h1
        have hσ0 : σ j = 0 := h1.symm
        simp [hσ0]
      | some d =>
        have hlc : ((upToPoly (Qs.get j)).map φ).leadingCoeff =
            ipEvalR (upCoeff (Qs.get j) d) y := by
          rw [Polynomial.leadingCoeff, hj.2, Polynomial.coeff_map, coeff_upToPoly]
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff (Qs.get j) d)) = _
          exact (ipEvalR_eq_aeval _ _).symm
        rw [hlc] at h1
        simpa using h1

private theorem realizeOR_atBotSignFormula {n : ℕ} (Qs : List (IPoly (n + 1)))
    (degs : List (Option ℕ)) (σ : Fin Qs.length → SignType) (y : Fin n → ℝ)
    (hprops : ∀ j : Fin Qs.length,
      match degs[j.val]? with
      | some none =>
        (upToPoly (Qs.get j)).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom = 0
      | some (some d) =>
        (upToPoly (Qs.get j)).map
            (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom ≠ 0 ∧
          ((upToPoly (Qs.get j)).map
            (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).natDegree = d
      | none => False) :
    RealizeOR (atBotSignFormula Qs degs σ) y ↔
      ∀ j : Fin Qs.length,
        SignType.sign ((((upToPoly (Qs.get j)).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).leadingCoeff) *
          (-1 : ℝ) ^ (((upToPoly (Qs.get j)).map
            (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).natDegree)) =
          σ j := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  simp only [atBotSignFormula, realizeOR_orAndList, List.mem_map]
  constructor
  · intro h j
    have h1 := h _ ⟨j, List.mem_finRange j, rfl⟩
    have hj := hprops j
    cases hdj : degs[j.val]? with
    | none => rw [hdj] at hj; exact False.elim hj
    | some deg =>
      rw [hdj] at h1 hj
      cases deg with
      | none =>
        rw [hj, Polynomial.leadingCoeff_zero, zero_mul, sign_zero]
        by_cases hσ0 : σ j = 0
        · exact hσ0.symm
        · simp [hσ0] at h1
      | some d =>
        have hlc : ((upToPoly (Qs.get j)).map φ).leadingCoeff =
            ipEvalR (upCoeff (Qs.get j) d) y := by
          rw [Polynomial.leadingCoeff, hj.2, Polynomial.coeff_map, coeff_upToPoly]
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff (Qs.get j) d)) = _
          exact (ipEvalR_eq_aeval _ _).symm
        rw [hlc, hj.2]
        by_cases hpar : d % 2 = 0
        · simp only [hpar, ↓reduceIte, realizeOR_ipSignFormula] at h1
          have hev : Even d := Nat.even_iff.mpr hpar
          rw [hev.neg_one_pow, mul_one]
          exact h1
        · simp only [hpar, ↓reduceIte, realizeOR_ipSignFormula, ipEvalR_neg] at h1
          have hodd : Odd d := Nat.odd_iff.mpr (by omega)
          rw [hodd.neg_one_pow, mul_neg_one]
          exact h1
  · rintro h _ ⟨j, _, rfl⟩
    have h1 := h j
    have hj := hprops j
    cases hdj : degs[j.val]? with
    | none => rw [hdj] at hj; exact False.elim hj
    | some deg =>
      rw [hdj] at hj
      cases deg with
      | none =>
        rw [hj, Polynomial.leadingCoeff_zero, zero_mul, sign_zero] at h1
        have hσ0 : σ j = 0 := h1.symm
        simp [hσ0]
      | some d =>
        have hlc : ((upToPoly (Qs.get j)).map φ).leadingCoeff =
            ipEvalR (upCoeff (Qs.get j) d) y := by
          rw [Polynomial.leadingCoeff, hj.2, Polynomial.coeff_map, coeff_upToPoly]
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff (Qs.get j) d)) = _
          exact (ipEvalR_eq_aeval _ _).symm
        rw [hlc, hj.2] at h1
        by_cases hpar : d % 2 = 0
        · simp only [hpar, ↓reduceIte, realizeOR_ipSignFormula]
          have hev : Even d := Nat.even_iff.mpr hpar
          rw [hev.neg_one_pow, mul_one] at h1
          exact h1
        · simp only [hpar, ↓reduceIte, realizeOR_ipSignFormula, ipEvalR_neg]
          have hodd : Odd d := Nat.odd_iff.mpr (by omega)
          rw [hodd.neg_one_pow, mul_neg_one] at h1
          exact h1

/-- Soundness and completeness of `elimOneQuantifier` for quantifier-free formulas. -/
theorem realizeOR_elimOneQuantifier {n : ℕ} {φ : langOR.Formula (Fin (n + 1))} (hφ : φ.IsQF)
    (y : Fin n → ℝ) :
    RealizeOR (elimOneQuantifier φ) y ↔ ∃ x : ℝ, RealizeOR φ (Fin.cons x y) := by
  set Qs := collectPolysQF φ
  set evalH : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  constructor
  · unfold elimOneQuantifier
    simp only [realizeOR_orOrList, List.mem_map]
    rintro ⟨_, ⟨degs, hdegs_mem, rfl⟩, hconj⟩
    simp only [realizeOR_orAnd] at hconj
    have hdp := degProfile_valid_and_props Qs degs hdegs_mem y hconj.1
    rcases hdp with ⟨_, hprops, hPne, hPdeg, hPlc, hPhi, _⟩
    set P := (stratumProd Qs degs).1
    set D := (stratumProd Qs degs).2
    have hPdeg' : ((upToPoly P).map evalH).natDegree = D := hPdeg
    have hsig := hconj.2
    simp only [realizeOR_orOrList, List.mem_map, List.mem_filter] at hsig
    obtain ⟨_, ⟨σ, ⟨_, hσ_eval⟩, rfl⟩, hcases⟩ := hsig
    have h_of_witness : (∃ x : ℝ, ∀ j : Fin Qs.length,
        SignType.sign (ipEvalR (Qs.get j) (Fin.cons x y)) = σ j) →
        ∃ x : ℝ, RealizeOR φ (Fin.cons x y) := by
      rintro ⟨x, hx⟩
      refine ⟨x, (evalQFOnSignMap_eq_true_iff hφ (lookupSign Qs σ) (Fin.cons x y)
        (fun p hp ↦ lookupSign_eq Qs σ (Fin.cons x y) hx hp)).mp hσ_eval⟩
    refine h_of_witness ?_
    simp only [realizeOR_orOr] at hcases
    rcases hcases with htop | hbot | hroot | hdroot
    · have htop' := (realizeOR_atTopSignFormula Qs degs σ y hprops).mp htop
      obtain ⟨B, hB⟩ := List.exists_signs_atTop (Qs.map fun q ↦ (upToPoly q).map evalH)
      refine ⟨B + 1, fun j ↦ ?_⟩
      rw [← eval_map_upToPoly (Qs.get j) (B + 1) y]
      have hmem : (upToPoly (Qs.get j)).map evalH ∈ Qs.map fun q ↦ (upToPoly q).map evalH :=
        List.mem_map.mpr ⟨Qs.get j, List.get_mem _ _, rfl⟩
      rw [hB _ hmem (B + 1) (by linarith)]
      exact htop' j
    · have hbot' := (realizeOR_atBotSignFormula Qs degs σ y hprops).mp hbot
      obtain ⟨B, hB⟩ := List.exists_signs_atBot (Qs.map fun q ↦ (upToPoly q).map evalH)
      refine ⟨B - 1, fun j ↦ ?_⟩
      rw [← eval_map_upToPoly (Qs.get j) (B - 1) y]
      have hmem : (upToPoly (Qs.get j)).map evalH ∈ Qs.map fun q ↦ (upToPoly q).map evalH :=
        List.mem_map.mpr ⟨Qs.get j, List.get_mem _ _, rfl⟩
      rw [hB _ hmem (B - 1) (by linarith)]
      exact hbot' j
    · split_ifs at hroot with hD1
      · obtain ⟨x, _, hx⟩ := (realizeOR_existsRootWithSignsDeg P Qs σ y hD1 hPlc hPhi).mp hroot
        exact ⟨x, hx⟩
      · simp at hroot
    · split_ifs at hdroot with hD2
      · have hDneR : ((D - 1 : ℕ) : ℝ) + 1 ≠ 0 := by
          have h1 : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
            have : D - 1 + 1 = D := by omega
            exact_mod_cast this
          rw [h1]
          exact Nat.cast_ne_zero.mpr (by omega)
        have hderiv_ne : (upToPoly (upDeriv P)).map evalH ≠ 0 := by
          rw [upToPoly_deriv, ← Polynomial.derivative_map]
          intro h0
          have hlc0 : ((upToPoly P).map evalH).derivative.coeff (D - 1) = 0 := by simp [h0]
          rw [Polynomial.coeff_derivative] at hlc0
          have hD1 : D - 1 + 1 = D := by omega
          rw [hD1] at hlc0
          have hc0 : ((upToPoly P).map evalH).coeff D = 0 :=
            (mul_eq_zero.mp hlc0).resolve_right hDneR
          rw [Polynomial.coeff_map, coeff_upToPoly] at hc0
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff P D)) = 0 at hc0
          rw [← ipEvalR_eq_aeval] at hc0
          exact hPlc hc0
        have hderiv_deg : ((upToPoly (upDeriv P)).map evalH).natDegree = D - 1 := by
          rw [upToPoly_deriv, ← Polynomial.derivative_map]
          have hle := Polynomial.natDegree_derivative_le (p := (upToPoly P).map evalH)
          have hge : D - 1 ≤ ((upToPoly P).map evalH).derivative.natDegree := by
            refine Polynomial.le_natDegree_of_ne_zero ?_
            rw [Polynomial.coeff_derivative]
            have hD1 : D - 1 + 1 = D := by omega
            rw [hD1]
            refine mul_ne_zero ?_ hDneR
            rw [Polynomial.coeff_map, coeff_upToPoly]
            change MvPolynomial.aeval y (ipToMvPoly (upCoeff P D)) ≠ 0
            rwa [← ipEvalR_eq_aeval]
          omega
        have hderiv_lc : ipEvalR (upCoeff (upDeriv P) (D - 1)) y ≠ 0 := by
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr hderiv_ne
          rw [Polynomial.leadingCoeff, hderiv_deg, Polynomial.coeff_map, coeff_upToPoly] at hlc
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff (upDeriv P) (D - 1))) ≠ 0 at hlc
          rwa [← ipEvalR_eq_aeval] at hlc
        have hderiv_hi : ∀ k, D - 1 < k → ipEvalR (upCoeff (upDeriv P) k) y = 0 := by
          intro k hk
          have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (p :=
            (upToPoly (upDeriv P)).map evalH) (by rw [hderiv_deg]; omega)
          rw [Polynomial.coeff_map, coeff_upToPoly] at hc
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff (upDeriv P) k)) = 0 at hc
          rwa [← ipEvalR_eq_aeval] at hc
        obtain ⟨x, _, hx⟩ := (realizeOR_existsRootWithSignsDeg (upDeriv P) Qs σ y (by omega)
          hderiv_lc hderiv_hi).mp hdroot
        exact ⟨x, hx⟩
      · simp at hdroot
  · rintro ⟨x, hx⟩
    obtain ⟨degs, hdegs_mem, hdegs_sat⟩ := exists_mem_allDegProfiles Qs y
    have hdp := degProfile_valid_and_props Qs degs hdegs_mem y hdegs_sat
    rcases hdp with ⟨_, hprops, hPne, hPdeg, hPlc, hPhi, hPdvd⟩
    set P := (stratumProd Qs degs).1
    set D := (stratumProd Qs degs).2
    set Py := (upToPoly P).map evalH
    have hPdeg' : Py.natDegree = D := hPdeg
    set σ : Fin Qs.length → SignType := fun j ↦ SignType.sign (ipEvalR (Qs.get j) (Fin.cons x y))
    have hσ_eval : evalQFOnSignMap (lookupSign Qs σ) φ = true :=
      (evalQFOnSignMap_eq_true_iff hφ (lookupSign Qs σ) (Fin.cons x y)
        (fun p hp ↦ lookupSign_eq Qs σ (Fin.cons x y) (fun _ ↦ rfl) hp)).mpr hx
    unfold elimOneQuantifier
    simp only [realizeOR_orOrList, List.mem_map]
    refine ⟨_, ⟨degs, hdegs_mem, rfl⟩, ?_⟩
    simp only [realizeOR_orAnd]
    refine ⟨hdegs_sat, ?_⟩
    simp only [realizeOR_orOrList, List.mem_map, List.mem_filter]
    refine ⟨_, ⟨σ, ⟨mem_allSignFuns σ, hσ_eval⟩, rfl⟩, ?_⟩
    simp only [realizeOR_orOr]
    obtain ⟨w, hw_mem, hw_case⟩ := Polynomial.exists_mem_signSamples Py hPne x
    have hsign_w : ∀ j : Fin Qs.length,
        SignType.sign (((upToPoly (Qs.get j)).map evalH).eval w) = σ j := by
      intro j
      change SignType.sign (((upToPoly (Qs.get j)).map evalH).eval w) =
        SignType.sign (ipEvalR (Qs.get j) (Fin.cons x y))
      have hev_x : ((upToPoly (Qs.get j)).map evalH).eval x =
          ipEvalR (Qs.get j) (Fin.cons x y) := eval_map_upToPoly (Qs.get j) x y
      rw [← hev_x]
      rcases hw_case with rfl | hnz
      · rfl
      · by_cases hqj0 : (upToPoly (Qs.get j)).map evalH = 0
        · rw [hqj0, Polynomial.eval_zero, Polynomial.eval_zero]
        · have hdvd := hPdvd j hqj0
          have hqnz : ∀ z ∈ Set.uIcc x w, ((upToPoly (Qs.get j)).map evalH).eval z ≠ 0 := by
            intro z hz h0
            obtain ⟨r, hr⟩ := hdvd
            apply hnz z hz
            rw [hr, Polynomial.eval_mul, h0, zero_mul]
          rcases le_total x w with hxw | hwx
          · rw [Set.uIcc_of_le hxw] at hqnz
            exact (Polynomial.sign_eval_const _ hxw hqnz).symm
          · rw [Set.uIcc_of_ge hwx] at hqnz
            exact Polynomial.sign_eval_const _ hwx hqnz
    rw [Polynomial.mem_signSamples] at hw_mem
    rcases hw_mem with hw_root | hw_droot | hw_bot | hw_top
    · right; right; left
      have hD1 : 1 ≤ D := by
        by_contra hlt
        have hD0 : D = 0 := by omega
        have hPconst : Py = Polynomial.C (Py.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (by rw [hPdeg', hD0])
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot, hPconst,
          Polynomial.eval_C] at hw_root
        apply hPne
        rw [hPconst, hw_root, map_zero]
      change RealizeOR (if 1 ≤ D then existsRootWithSignsDeg P D Qs σ else orBot) y
      simp only [hD1, ↓reduceIte]
      rw [realizeOR_existsRootWithSignsDeg P Qs σ y hD1 hPlc hPhi]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot] at hw_root
      refine ⟨w, ?_, fun j ↦ ?_⟩
      · rw [← eval_map_upToPoly P w y]; exact hw_root
      · rw [← eval_map_upToPoly (Qs.get j) w y]; exact hsign_w j
    · right; right; right
      have hderiv_ne : Py.derivative ≠ 0 := by
        intro h0
        simp [h0] at hw_droot
      have hD2 : 2 ≤ D := by
        by_contra hlt
        have hDle : D ≤ 1 := by omega
        have hdeg0 : Py.derivative.natDegree = 0 := by
          have := Polynomial.natDegree_derivative_le (p := Py)
          omega
        have hconst : Py.derivative = Polynomial.C (Py.derivative.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hderiv_ne, Polynomial.IsRoot, hconst,
          Polynomial.eval_C] at hw_droot
        apply hderiv_ne
        rw [hconst, hw_droot, map_zero]
      change RealizeOR (if 2 ≤ D then existsRootWithSignsDeg (upDeriv P) (D - 1) Qs σ else orBot) y
      simp only [hD2, ↓reduceIte]
      have hDneR : ((D - 1 : ℕ) : ℝ) + 1 ≠ 0 := by
        have h1 : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by
          have : D - 1 + 1 = D := by omega
          exact_mod_cast this
        rw [h1]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hderiv_deg : ((upToPoly (upDeriv P)).map evalH).natDegree = D - 1 := by
        rw [upToPoly_deriv, ← Polynomial.derivative_map]
        change Py.derivative.natDegree = D - 1
        have hle := Polynomial.natDegree_derivative_le (p := Py)
        have hge : D - 1 ≤ Py.derivative.natDegree := by
          refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [Polynomial.coeff_derivative]
          have hD1 : D - 1 + 1 = D := by omega
          rw [hD1]
          refine mul_ne_zero ?_ hDneR
          rw [Polynomial.coeff_map, coeff_upToPoly]
          change MvPolynomial.aeval y (ipToMvPoly (upCoeff P D)) ≠ 0
          rwa [← ipEvalR_eq_aeval]
        omega
      have hderiv_lc : ipEvalR (upCoeff (upDeriv P) (D - 1)) y ≠ 0 := by
        have hne' : (upToPoly (upDeriv P)).map evalH ≠ 0 := by
          rw [upToPoly_deriv, ← Polynomial.derivative_map]
          exact hderiv_ne
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne'
        rw [Polynomial.leadingCoeff, hderiv_deg, Polynomial.coeff_map, coeff_upToPoly] at hlc
        change MvPolynomial.aeval y (ipToMvPoly (upCoeff (upDeriv P) (D - 1))) ≠ 0 at hlc
        rwa [← ipEvalR_eq_aeval] at hlc
      have hderiv_hi : ∀ k, D - 1 < k → ipEvalR (upCoeff (upDeriv P) k) y = 0 := by
        intro k hk
        have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (p :=
          (upToPoly (upDeriv P)).map evalH) (by rw [hderiv_deg]; omega)
        rw [Polynomial.coeff_map, coeff_upToPoly] at hc
        change MvPolynomial.aeval y (ipToMvPoly (upCoeff (upDeriv P) k)) = 0 at hc
        rwa [← ipEvalR_eq_aeval] at hc
      rw [realizeOR_existsRootWithSignsDeg (upDeriv P) Qs σ y (by omega) hderiv_lc hderiv_hi]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hderiv_ne, Polynomial.IsRoot] at hw_droot
      refine ⟨w, ?_, fun j ↦ ?_⟩
      · rw [← eval_map_upToPoly (upDeriv P) w y, upToPoly_deriv, ← Polynomial.derivative_map]
        exact hw_droot
      · rw [← eval_map_upToPoly (Qs.get j) w y]; exact hsign_w j
    · right; left
      rw [realizeOR_atBotSignFormula Qs degs σ y hprops]
      obtain ⟨B, hB⟩ := List.exists_signs_atBot (Qs.map fun q ↦ (upToPoly q).map evalH)
      set x' := min (w - 1) (B - 1)
      have hx'w : x' ≤ w := le_trans (min_le_left _ _) (by linarith)
      have hx'B : x' < B := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hPnz : ∀ z ∈ Set.Icc x' w, Py.eval z ≠ 0 := by
        intro z hz h0
        have hr_mem : z ∈ Py.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
          exact h0
        have hle_sum : |z| ≤ ∑ r ∈ Py.roots.toFinset, |r| :=
          Finset.single_le_sum (fun r _ ↦ abs_nonneg r) hr_mem
        have hz_neg : -|z| ≤ z := neg_abs_le z
        have hzw : z ≤ w := hz.2
        linarith [hw_bot]
      intro j
      rw [← hsign_w j]
      have hmem : (upToPoly (Qs.get j)).map evalH ∈ Qs.map fun q ↦ (upToPoly q).map evalH :=
        List.mem_map.mpr ⟨Qs.get j, List.get_mem _ _, rfl⟩
      rw [← hB _ hmem x' hx'B]
      by_cases hqj0 : (upToPoly (Qs.get j)).map evalH = 0
      · rw [hqj0, Polynomial.eval_zero, Polynomial.eval_zero]
      · obtain ⟨r, hr⟩ := hPdvd j hqj0
        exact Polynomial.sign_eval_const _ hx'w fun z hz h0 ↦ hPnz z hz (by
          rw [hr, Polynomial.eval_mul, h0, zero_mul])
    · left
      rw [realizeOR_atTopSignFormula Qs degs σ y hprops]
      obtain ⟨B, hB⟩ := List.exists_signs_atTop (Qs.map fun q ↦ (upToPoly q).map evalH)
      set x' := max (w + 1) (B + 1)
      have hwx' : w ≤ x' := le_trans (by linarith) (le_max_left _ _)
      have hBx' : B < x' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hPnz : ∀ z ∈ Set.Icc w x', Py.eval z ≠ 0 := by
        intro z hz h0
        have hr_mem : z ∈ Py.roots.toFinset := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
          exact h0
        have hle_sum : |z| ≤ ∑ r ∈ Py.roots.toFinset, |r| :=
          Finset.single_le_sum (fun r _ ↦ abs_nonneg r) hr_mem
        have hz_pos : z ≤ |z| := le_abs_self z
        have hwz : w ≤ z := hz.1
        linarith [hw_top]
      intro j
      rw [← hsign_w j]
      have hmem : (upToPoly (Qs.get j)).map evalH ∈ Qs.map fun q ↦ (upToPoly q).map evalH :=
        List.mem_map.mpr ⟨Qs.get j, List.get_mem _ _, rfl⟩
      rw [← hB _ hmem x' hBx']
      by_cases hqj0 : (upToPoly (Qs.get j)).map evalH = 0
      · rw [hqj0, Polynomial.eval_zero, Polynomial.eval_zero]
      · obtain ⟨r, hr⟩ := hPdvd j hqj0
        exact (Polynomial.sign_eval_const _ hwx' fun z hz h0 ↦ hPnz z hz (by
          rw [hr, Polynomial.eval_mul, h0, zero_mul])).symm

/-! ### Full computable quantifier elimination and `Th(ℝ₀)` decision procedure -/

/-- Relabel `Fin n ⊕ Fin k` into `Fin (n + k)` preserving free variables first, then bound
variables in order (so `n + (k + 1) = (n + k) + 1` definitionally). -/
def bfIdxToFin {n k : ℕ} : Fin n ⊕ Fin k → Fin (n + k)
  | Sum.inl j => Fin.castAdd k j
  | Sum.inr i => Fin.natAdd n i

/-- Assignment on `Fin (n + k)` matching `bfIdxToFin` for `(v, xs)`. -/
def bfEnv {n k : ℕ} (v : Fin n → ℝ) (xs : Fin k → ℝ) : Fin (n + k) → ℝ :=
  Fin.addCases v xs

/-- Cyclic shift moving `Fin.last m` to coordinate `0` and shifting `j.castSucc` to `j.succ`. -/
def shiftLastToZero {m : ℕ} : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases 0 Fin.succ

private theorem bfEnv_comp_bfIdxToFin {n k : ℕ} (v : Fin n → ℝ) (xs : Fin k → ℝ) :
    bfEnv v xs ∘ bfIdxToFin = Sum.elim v xs := by
  ext s
  cases s with
  | inl j => simp [bfEnv, bfIdxToFin]
  | inr i => simp [bfEnv, bfIdxToFin]

private theorem bfEnv_snoc {n k : ℕ} (v : Fin n → ℝ) (xs : Fin k → ℝ) (a : ℝ) :
    bfEnv v (Fin.snoc xs a) = Fin.snoc (bfEnv v xs) a := by
  ext idx
  refine Fin.addCases (fun j : Fin n ↦ ?_) (fun i : Fin (k + 1) ↦ ?_) idx
  · simp only [bfEnv, Fin.addCases_left]
    have hcast : Fin.castAdd (k + 1) j = (Fin.castAdd k j).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
    simp [bfEnv]
  · simp only [bfEnv, Fin.addCases_right]
    cases i using Fin.lastCases with
    | last =>
      have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by
        ext; simp
      rw [hlast, Fin.snoc_last]
      simp
    | cast i' =>
      have hcast : Fin.natAdd n i'.castSucc = (Fin.natAdd n i').castSucc := by
        ext; simp
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
      simp [bfEnv]

private theorem cons_comp_shiftLastToZero {m : ℕ} (a : ℝ) (w : Fin m → ℝ) :
    Fin.cons a w ∘ shiftLastToZero = Fin.snoc w a := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [shiftLastToZero]
  | cast j => simp [shiftLastToZero]

/-- Recursive computable quantifier elimination on `langOR.BoundedFormula (Fin n) k`. -/
def elimQEBounded (n : ℕ) :
    {k : ℕ} → langOR.BoundedFormula (Fin n) k → langOR.Formula (Fin (n + k))
  | _, BoundedFormula.falsum => orBot
  | _, BoundedFormula.equal t₁ t₂ =>
    orEq (t₁.relabel (Sum.inl ∘ bfIdxToFin)) (t₂.relabel (Sum.inl ∘ bfIdxToFin))
  | _, BoundedFormula.rel r ts =>
    match r with
    | Sum.inl r0 => Empty.elim r0
    | Sum.inr r1 =>
      match r1 with
      | FirstOrder.Language.orderRel.le =>
        orLe ((ts 0).relabel (Sum.inl ∘ bfIdxToFin)) ((ts 1).relabel (Sum.inl ∘ bfIdxToFin))
  | _, BoundedFormula.imp φ ψ => orImp (elimQEBounded n φ) (elimQEBounded n ψ)
  | _, BoundedFormula.all φ =>
    orNot (elimOneQuantifier (orRelabel shiftLastToZero (orNot (elimQEBounded n φ))))

private theorem isQF_elimQEBounded (n : ℕ) :
    ∀ {k : ℕ} (φ : langOR.BoundedFormula (Fin n) k), (elimQEBounded n φ).IsQF
  | _, BoundedFormula.falsum => isQF_orBot
  | _, BoundedFormula.equal _ _ => isQF_orEq _ _
  | _, BoundedFormula.rel r _ => by
    cases r with
    | inl r0 => exact Empty.elim r0
    | inr r1 =>
      cases r1 with
      | le => exact isQF_orLe _ _
  | _, BoundedFormula.imp φ ψ => isQF_orImp (isQF_elimQEBounded n φ) (isQF_elimQEBounded n ψ)
  | k, BoundedFormula.all φ =>
    isQF_orNot (isQF_elimOneQuantifier
      (orRelabel (shiftLastToZero (m := n + k)) (orNot (elimQEBounded n φ))))

private theorem realizeOR_elimQEBounded (n : ℕ) :
    ∀ {k : ℕ} (φ : langOR.BoundedFormula (Fin n) k) (v : Fin n → ℝ) (xs : Fin k → ℝ),
      RealizeOR (elimQEBounded n φ) (bfEnv v xs) ↔ RealizeBoundedOR φ v xs
  | _, BoundedFormula.falsum, v, xs => by
    rw [elimQEBounded, realizeOR_orBot, realizeBoundedOR_falsum]
  | _, BoundedFormula.equal t₁ t₂, v, xs => by
    rw [elimQEBounded, realizeOR_orEq, realizeTermOR_relabel, realizeTermOR_relabel,
      realizeBoundedOR_equal]
    have hcomp : Sum.elim (bfEnv v xs) (default : Fin 0 → ℝ) ∘ (Sum.inl ∘ bfIdxToFin) =
        Sum.elim v xs := by
      ext s
      change bfEnv v xs (bfIdxToFin s) = Sum.elim v xs s
      exact congrFun (bfEnv_comp_bfIdxToFin v xs) s
    rw [hcomp]
  | _, BoundedFormula.rel r ts, v, xs => by
    cases r with
    | inl r0 => exact Empty.elim r0
    | inr r1 =>
      cases r1 with
      | le =>
        rw [elimQEBounded, realizeOR_orLe, realizeTermOR_relabel, realizeTermOR_relabel,
          realizeBoundedOR_rel_le]
        have hcomp : Sum.elim (bfEnv v xs) (default : Fin 0 → ℝ) ∘ (Sum.inl ∘ bfIdxToFin) =
            Sum.elim v xs := by
          ext s
          change bfEnv v xs (bfIdxToFin s) = Sum.elim v xs s
          exact congrFun (bfEnv_comp_bfIdxToFin v xs) s
        rw [hcomp]
  | _, BoundedFormula.imp φ ψ, v, xs => by
    rw [elimQEBounded, realizeOR_orImp, realizeBoundedOR_imp,
      realizeOR_elimQEBounded n φ v xs, realizeOR_elimQEBounded n ψ v xs]
  | _, BoundedFormula.all φ, v, xs => by
    rw [elimQEBounded, realizeOR_orNot, realizeBoundedOR_all,
      realizeOR_elimOneQuantifier (isQF_orRelabel _ (isQF_orNot (isQF_elimQEBounded n φ)))]
    simp only [realizeOR_orRelabel, realizeOR_orNot, not_exists, not_not]
    refine forall_congr' fun a ↦ ?_
    rw [cons_comp_shiftLastToZero, ← bfEnv_snoc v xs a]
    exact realizeOR_elimQEBounded n φ v (Fin.snoc xs a)

/-- Computable quantifier elimination for `langOR.Formula (Fin n)`. -/
def elimQuantifiers {n : ℕ} (φ : langOR.Formula (Fin n)) : langOR.Formula (Fin n) :=
  elimQEBounded n φ

/-- `elimQuantifiers φ` is always quantifier-free. -/
theorem isQF_elimQuantifiers {n : ℕ} (φ : langOR.Formula (Fin n)) :
    (elimQuantifiers φ).IsQF :=
  isQF_elimQEBounded n φ

/-- Semantic soundness of computable quantifier elimination `elimQuantifiers`. -/
theorem realizeOR_elimQuantifiers {n : ℕ} (φ : langOR.Formula (Fin n)) (v : Fin n → ℝ) :
    RealizeOR (elimQuantifiers φ) v ↔ RealizeOR φ v := by
  have hv : v = bfEnv v (default : Fin 0 → ℝ) := by
    ext i
    simp only [bfEnv, Fin.addCases]
    split_ifs with h
    · congr 1
    · omega
  rw [elimQuantifiers]
  conv_lhs => rw [hv]
  rw [realizeOR_elimQEBounded n φ v default, ← realizeOR_iff_realizeBoundedOR]

/-- Computable evaluator for a quantifier-free `langOR.Formula (Fin 0)` over `ℤ`. -/
def evalQF0 : langOR.Formula (Fin 0) → Bool
  | BoundedFormula.falsum => false
  | BoundedFormula.equal t₁ t₂ =>
    decide ((termToIPoly (termElimZero t₁)).valZero = (termToIPoly (termElimZero t₂)).valZero)
  | BoundedFormula.rel r ts =>
    match r with
    | Sum.inl r0 => Empty.elim r0
    | Sum.inr r1 =>
      match r1 with
      | FirstOrder.Language.orderRel.le =>
        decide ((termToIPoly (termElimZero (ts 0))).valZero ≤
          (termToIPoly (termElimZero (ts 1))).valZero)
  | BoundedFormula.imp φ ψ => (!evalQF0 φ) || evalQF0 ψ
  | BoundedFormula.all _ => false

private theorem evalQF0_eq_true_iff :
    ∀ {φ : langOR.Formula (Fin 0)}, φ.IsQF → (evalQF0 φ = true ↔ RealizeOR φ Fin.elim0)
  | BoundedFormula.falsum, _ => by
    rw [evalQF0, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_falsum]
    simp
  | BoundedFormula.equal t₁ t₂, _ => by
    have heval0 : ∀ t : langOR.Term (Fin 0 ⊕ Fin 0),
        RealizeTermOR t (Sum.elim Fin.elim0 default) =
          ((termToIPoly (termElimZero t)).valZero : ℝ) := fun t ↦ by
      rw [← realizeTermOR_termElimZero t Fin.elim0 default, ← ipEvalR_termToIPoly, ipEvalR_zero_dim]
    rw [evalQF0, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_equal]
    simp only [decide_eq_true_eq, heval0, Int.cast_inj]
  | BoundedFormula.rel r ts, _ => by
    cases r with
    | inl r0 => exact Empty.elim r0
    | inr r1 =>
      cases r1 with
      | le =>
        have heval0 : ∀ t : langOR.Term (Fin 0 ⊕ Fin 0),
            RealizeTermOR t (Sum.elim Fin.elim0 default) =
              ((termToIPoly (termElimZero t)).valZero : ℝ) := fun t ↦ by
          rw [← realizeTermOR_termElimZero t Fin.elim0 default, ← ipEvalR_termToIPoly,
            ipEvalR_zero_dim]
        rw [evalQF0, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_rel_le]
        simp only [decide_eq_true_eq, heval0, Int.cast_le]
  | BoundedFormula.imp φ₁ φ₂, hφ => by
    cases hφ with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ =>
      rw [evalQF0, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_imp]
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      have h1 := evalQF0_eq_true_iff h₁
      have h2 := evalQF0_eq_true_iff h₂
      rw [realizeOR_iff_realizeBoundedOR] at h1 h2
      cases hval1 : evalQF0 φ₁ <;> simp_all
  | BoundedFormula.all _, hφ => by
    cases hφ with
    | of_isAtomic ha => cases ha

/-- Computable decision procedure for `Th(ℝ, +, ·, <, 0, 1)`. -/
def decideThR0 (σ : langOR.Sentence) : Bool :=
  evalQF0 (elimQuantifiers (sentenceToFormula0 σ))

/-- Soundness and completeness of `decideThR0`. -/
theorem decideThR0_eq_true_iff (σ : langOR.Sentence) :
    decideThR0 σ = true ↔ RealizeORSentence σ := by
  rw [decideThR0, evalQF0_eq_true_iff (isQF_elimQuantifiers _), realizeOR_elimQuantifiers,
    realizeOR_sentenceToFormula0]

end

end Papers.arxiv_2410_13053
