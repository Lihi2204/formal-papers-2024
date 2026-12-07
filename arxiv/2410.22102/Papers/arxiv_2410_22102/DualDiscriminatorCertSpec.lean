module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.DualDiscriminatorCertPoly2

/-!
# Dual Discriminator: Certificate Soundness for Stage 1 and Substage 2a

This module proves the exact algebraic and `degLex`-degree certificate invariants (`RawCertValid`,
`rawCertEval`) for Stage 1 linear non-representative elimination (`buildLinSubTable`,
`elimLinTerm`) and Substage 2a local CPC reduction (`splitMonomOnY`, `reduceTermOneCPC`,
`reduceTermAllCPC`).

## Main definitions

* `Papers.arxiv_2410_22102.RawCertValid` / `Papers.arxiv_2410_22102.rawCertEval`: valid
  `degLex` Gröbner certificate invariant and polynomial evaluation of a `RawCert`.

## Main results

* `Papers.arxiv_2410_22102.buildLinSubTable_spec`: soundness and coverage of `buildLinSubTable`.
* `Papers.arxiv_2410_22102.stage1_elim_spec`: exact soundness of Stage 1 elimination.
* `Papers.arxiv_2410_22102.reduceTermAllCPC_spec`: exact soundness and CPC-irreducibility of
  Substage 2a.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism

section CertSpecHelpers

private theorem getLastD_eq_getLast_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton _ _ _ => simp

/-- Valid Gröbner certificate invariant relative to a basis `G` and target polynomial `f`. -/
@[expose]
def RawCertValid {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℚ))
    (f : MvPolynomial (Fin n) ℚ) (cert : RawCert) : Prop :=
  ∀ e ∈ cert, RawPoly.WF n e.1 ∧ RawPoly.WF n e.2 ∧
    rawToMvPoly n e.2 ∈ G ∧ rawToMvPoly n e.1 ≠ 0 ∧ rawToMvPoly n e.2 ≠ 0 ∧
    (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn
      (_root_.MonomialOrder.degLex.degree (rawToMvPoly n e.1 * rawToMvPoly n e.2)) ≤
      _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))

/-- The empty certificate `[]` is always `RawCertValid`. -/
theorem rawCertValid_nil {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℚ))
    (f : MvPolynomial (Fin n) ℚ) : RawCertValid G f [] := by
  simp [RawCertValid]

/-- Polynomial value `∑ (h_i * g_i)` of a raw membership certificate `cert : RawCert`. -/
@[expose]
noncomputable def rawCertEval (n : ℕ) (cert : RawCert) : MvPolynomial (Fin n) ℚ :=
  (cert.map fun e ↦ rawToMvPoly n e.1 * rawToMvPoly n e.2).sum

/-- `rawCertEval` of `[]` is `0`. -/
theorem rawCertEval_nil (n : ℕ) : rawCertEval n [] = 0 := rfl

/-- `rawCertEval` of a single entry `[(q, g)]` is `rawToMvPoly n q * rawToMvPoly n g`. -/
theorem rawCertEval_singleton (n : ℕ) (q g : RawPoly) :
    rawCertEval n [(q, g)] = rawToMvPoly n q * rawToMvPoly n g := by
  simp [rawCertEval]

/-- Sum-of-products characterization of `rawCertEval`. -/
theorem rawCertEval_eq_sum_map (n : ℕ) (cert : RawCert) :
    rawCertEval n cert = (cert.map fun e ↦ rawToMvPoly n e.1 * rawToMvPoly n e.2).sum := rfl

/-- `rawCertEval` turns `List.flatten` into a list sum. -/
theorem rawCertEval_flatten (n : ℕ) (ls : List RawCert) :
    rawCertEval n ls.flatten = (ls.map (rawCertEval n)).sum := by
  induction ls with
  | nil => simp [rawCertEval]
  | cons c cs ih => simp [rawCertEval, List.map_append, ← ih]

private theorem mul_list_sum {R : Type*} [Semiring R] (a : R) (l : List R) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private theorem list_sum_map_add {R α : Type*} [AddCommMonoid R] (l : List α)
    (f g : α → R) : (l.map f).sum + (l.map g).sum = (l.map fun x ↦ f x + g x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

private theorem degLex_add_le_add_right {n : ℕ} {α β : Fin n →₀ ℕ} (γ : Fin n →₀ ℕ)
    (h : _root_.MonomialOrder.degLex.toSyn α ≤ _root_.MonomialOrder.degLex.toSyn β) :
    _root_.MonomialOrder.degLex.toSyn (α + γ) ≤ _root_.MonomialOrder.degLex.toSyn (β + γ) := by
  rw [map_add, map_add]; exact add_le_add_left h _

/-- Every variable index in `rawMonomMul m₁ m₂` comes from `m₁` or `m₂`. -/
theorem mem_rawMonomMul_or {n : ℕ} {m₁ m₂ : RawMonom} (h₁ : RawMonom.WF n m₁)
    (h₂ : RawMonom.WF n m₂) {w : ℕ} (hw : w ∈ rawMonomMul m₁ m₂) :
    w ∈ m₁ ∨ w ∈ m₂ := by
  obtain ⟨hmw, _, hmm⟩ := rawMonomMul_spec h₁ h₂
  have hwn : w < n := hmw.2 w hw
  have hc := DFunLike.congr_fun hmm ⟨w, hwn⟩
  rw [Finsupp.add_apply, rawToMonom_apply, rawToMonom_apply, rawToMonom_apply] at hc
  dsimp only at hc
  have hpos : 0 < (rawMonomMul m₁ m₂).count w := List.count_pos_iff.2 hw
  by_contra hnot; push Not at hnot
  rw [List.count_eq_zero.2 hnot.1, List.count_eq_zero.2 hnot.2] at hc; omega

/-- Folding `rawPolyAdd` preserves well-formedness, any monomial-only term invariant `P`, and adds
polynomial evaluations. -/
theorem foldl_rawPolyAdd_spec {n : ℕ} (init : RawPoly) (ls : List RawPoly)
    (P : RawMonom → Prop) (hiw : RawPoly.WF n init) (hiP : ∀ t ∈ init, P t.1)
    (hls : ∀ p ∈ ls, RawPoly.WF n p ∧ ∀ t ∈ p, P t.1) :
    RawPoly.WF n (ls.foldl rawPolyAdd init) ∧
    (∀ t ∈ ls.foldl rawPolyAdd init, P t.1) ∧
    rawToMvPoly n (ls.foldl rawPolyAdd init) =
      rawToMvPoly n init + (ls.map (rawToMvPoly n)).sum := by
  have hadd2 : ∀ p₁ p₂ : RawPoly, RawPoly.WF n p₁ → RawPoly.WF n p₂ →
      (∀ t ∈ p₁, P t.1) → (∀ t ∈ p₂, P t.1) →
      RawPoly.WF n (rawPolyAdd p₁ p₂) ∧ (∀ t ∈ rawPolyAdd p₁ p₂, P t.1) ∧
      rawToMvPoly n (rawPolyAdd p₁ p₂) = rawToMvPoly n p₁ + rawToMvPoly n p₂ := by
    intro p₁ p₂ h1 h2 hs1 hs2
    obtain ⟨hw, hm⟩ := rawPolyAdd_spec h1 h2
    refine ⟨hw, fun t ht ↦ ?_, hm⟩
    have htw := (hw.1 t ht).1
    have hnz : (rawToMvPoly n (rawPolyAdd p₁ p₂)).coeff (rawToMonom n t.1) ≠ 0 := by
      rw [← rawPolyCoeff_spec hw htw, (rawPolyCoeff_of_mem hw ht).1]
      exact (hw.1 t ht).2
    rw [hm] at hnz
    rcases Finset.mem_union.1 (support_add (mem_support_iff.2 hnz)) with ha | hb
    · have hc1 := coeff_rawToMvPoly_of_wf h1 (rawToMonom n t.1)
      rw [monomToRaw_rawToMonom htw] at hc1
      cases hf : p₁.find? (fun x ↦ decide (x.1 = t.1)) with
      | none => rw [hf] at hc1; exact absurd hc1 (mem_support_iff.1 ha)
      | some x =>
        have hxe : x.1 = t.1 := by simpa using List.find?_some hf
        exact hxe ▸ hs1 x (List.mem_of_find?_eq_some hf)
    · have hc2 := coeff_rawToMvPoly_of_wf h2 (rawToMonom n t.1)
      rw [monomToRaw_rawToMonom htw] at hc2
      cases hf : p₂.find? (fun x ↦ decide (x.1 = t.1)) with
      | none => rw [hf] at hc2; exact absurd hc2 (mem_support_iff.1 hb)
      | some x =>
        have hxe : x.1 = t.1 := by simpa using List.find?_some hf
        exact hxe ▸ hs2 x (List.mem_of_find?_eq_some hf)
  revert hls
  induction ls using List.reverseRecOn with
  | nil => intro _; exact ⟨hiw, hiP, by simp⟩
  | append_singleton rs p ih =>
    intro hls; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2, h3⟩ := ih fun q hq ↦ hls q (List.mem_append_left _ hq)
    have hp := hls p (by simp)
    obtain ⟨hw, hs, hm⟩ := hadd2 _ p h1 hp.1 h2 hp.2
    exact ⟨hw, hs, by rw [hm, h3, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, add_assoc]⟩

/-- Raw generator list assembled by Algorithm 3 in the satisfiable branch. -/
@[expose]
noncomputable def buildRawAllGB (D : Finset ℚ) (n : ℕ) (net : RawNet) : List RawPoly :=
  let m := D.card; let dl := domList D
  let s2Cls := size2RawClasses n m net
  let cpcCls := cpcRawClasses n m net
  let allReps := (s2Cls.map fun e ↦ [e.getLastD 0]) ++ (buildCPCBlks n m net).map Prod.fst
  let fanG := (List.range allReps.length).flatMap fun i ↦
    ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
      crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
  ((singletonRawVars n m net).map fun pa ↦ rawDomainPoly pa.1 [dl.getD pa.2 0]) ++
    s2Cls.flatMap (size2ClassRawGB dl n m net) ++
    cpcCls.flatMap (cpcClassRawGB D n net) ++ fanG

/-- Set of representative variable indices `Z` kept after Stage 1. -/
@[expose]
def repVarSet (n m : ℕ) (net : RawNet) : Set ℕ :=
  let allReps := ((size2RawClasses n m net).map fun e ↦ [e.getLastD 0]) ++
    (buildCPCBlks n m net).map Prod.fst
  {v | ∃ Y ∈ allReps, v ∈ Y}

/-- In the satisfiable branch, `dualDiscGB Γ C` equals
`((buildRawAllGB D n net).map (rawToMvPoly n)).toFinset`, and every `g ∈ buildRawAllGB D n net`
is well-formed and belongs to `dualDiscGB Γ C`. -/
theorem buildRawAllGB_wf_and_eq {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (C : Instance Γ)
    (hno_emp : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = false)
    (hn0 : C.numVars ≠ 0) (hm0 : D.card ≠ 0)
    (hne_b : netHasEmptyDom C.numVars D.card (pcNet D C) = false) :
    dualDiscGB Γ C =
      ((buildRawAllGB D C.numVars (pcNet D C)).map (rawToMvPoly C.numVars)).toFinset ∧
    ∀ g ∈ buildRawAllGB D C.numVars (pcNet D C),
      RawPoly.WF C.numVars g ∧ rawToMvPoly C.numVars g ∈ dualDiscGB Γ C := by
  classical
  set n := C.numVars; set m := D.card; set dl := domList D
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  obtain ⟨_, hpc, hdom_eq, _, _⟩ := (stabilizePC_exact hΓ C (Or.inr hno_emp)).2.2 hne_b
  have hdom_ne : ∀ p : Fin n, (netDom n net p).Nonempty := fun p ↦ (hdom_eq p).1
  obtain ⟨hs2_wf, _, _, hs2_iff⟩ := buildPermClasses_spec 2 2 hpc hdom_ne
  have hall_wf : ∀ g ∈ buildRawAllGB D n net, RawPoly.WF n g := fun g hg ↦ by
    rcases List.mem_append.1 hg with h123 | h4
    · rcases List.mem_append.1 h123 with h12 | h3
      · rcases List.mem_append.1 h12 with h1 | h2
        · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h1
          simp only [singletonRawVars_eq_map_filter, List.mem_map, List.mem_filter,
            List.mem_range] at hpa
          obtain ⟨p, ⟨hpn, _⟩, rfl⟩ := hpa; exact (rawDomainPoly_spec hpn _).1
        · obtain ⟨e, he, hge⟩ := List.mem_flatMap.1 h2
          obtain ⟨hene, hes, hein⟩ := hs2_wf e he
          set r := e.getLastD 0
          have hrm : r ∈ e := by
            rw [show r = e.getLast hene from getLastD_eq_getLast_of_ne_nil hene]
            exact List.getLast_mem hene
          have hrn := (hein r hrm).1
          rcases List.mem_cons.1 hge with rfl | hgl
          · exact (rawDomainPoly_spec hrn _).1
          · obtain ⟨j, hjf, rfl⟩ := List.mem_map.1 hgl
            obtain ⟨hje, hjne_b⟩ := List.mem_filter.1 hjf
            have hjne := of_decide_eq_true hjne_b
            have hjr : j < r := by
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hje
              have hrl : r = e[e.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hene) (by omega)) :=
                (getLastD_eq_getLast_of_ne_nil hene).trans (List.getLast_eq_getElem hene)
              change e[idx] ≠ r at hjne
              rw [hrl] at hjne ⊢
              exact List.pairwise_iff_getElem.1 hes idx _ hidx _
                (lt_of_le_of_ne (Nat.le_sub_one_of_lt hidx) fun h ↦ hjne (by simp [h]))
            have hsr2 : (netDomIndices n m net r).length = 2 := by
              have h := (hein r hrm).2; exact le_antisymm (h.2.resolve_left (by decide)) h.1
            have hnd : (netDomIndices n m net r).Nodup := List.nodup_range.filter _
            obtain ⟨b1i, b2i, hsre⟩ : ∃ x y, netDomIndices n m net r = [x, y] := by
              cases hl : netDomIndices n m net r with
              | nil => simp [hl] at hsr2
              | cons x xs => cases xs with
                | nil => simp [hl] at hsr2
                | cons y ys =>
                  cases ys with | nil => exact ⟨x, y, rfl⟩ | cons _ _ => simp [hl] at hsr2
            obtain ⟨h1m, h1d⟩ := (mem_netDomIndices_iff (D := D) ⟨r, hrn⟩ b1i).1
              (by rw [hsre]; simp)
            obtain ⟨h2m, h2d⟩ := (mem_netDomIndices_iff (D := D) ⟨r, hrn⟩ b2i).1
              (by rw [hsre]; simp)
            obtain ⟨ha1m, _, hr1⟩ :=
              netPermPartner_spec hpc ⟨r, hrn⟩ ⟨j, hjr.trans hrn⟩ h1m h1d
            obtain ⟨ha2m, _, hr2⟩ :=
              netPermPartner_spec hpc ⟨r, hrn⟩ ⟨j, hjr.trans hrn⟩ h2m h2d
            have hperm := (netIsPerm_iff hpc hdom_ne ⟨r, hrn⟩ ⟨j, hjr.trans hrn⟩).1
              ((hs2_iff e he r hrm ⟨j, hjr.trans hrn⟩).1 hje)
            have hbq : dl.getD b1i 0 ≠ dl.getD b2i 0 := fun he ↦ by
              rw [domList_getD_eq h1m, domList_getD_eq h2m] at he
              have hc := congrArg (fun d ↦ (domToIdx d).1)
                (Subtype.ext he : idxToDom (D := D) ⟨b1i, h1m⟩ = idxToDom ⟨b2i, h2m⟩)
              simp only [domToIdx_idxToDom] at hc
              rw [hsre] at hnd; exact (List.nodup_cons.1 hnd).1 (by simp [hc])
            have haq : dl.getD (netPermPartner n m net r j b1i) 0 ≠
                dl.getD (netPermPartner n m net r j b2i) 0 := fun he ↦ by
              rw [domList_getD_eq ha1m, domList_getD_eq ha2m] at he
              exact hbq (by
                rw [domList_getD_eq h1m, domList_getD_eq h2m,
                  congrArg Subtype.val (hperm.2 _ _ _ hr1
                    ((Subtype.ext he : idxToDom (D := D) ⟨_, ha1m⟩ = _) ▸ hr2))])
            dsimp only; rw [hsre]
            exact (rawLinePoly_spec hjr hrn haq hbq).1
      · obtain ⟨xi, hxi, hgx⟩ := List.mem_flatMap.1 h3
        exact ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.2.2.2.2.2.1 g hgx).1
    · set allReps := ((size2RawClasses n m net).map fun e ↦ [e.getLastD 0]) ++
        (buildCPCBlks n m net).map Prod.fst
      simp only [List.mem_flatMap, List.mem_range, List.mem_filter,
        crossTwoFanRawGB_eq_flatMap, List.mem_filterMap] at h4
      obtain ⟨i, hi, j, ⟨hj, _⟩, y, hy, z, hz, hopt⟩ := h4
      have hrn : ∀ (k : ℕ) (hk : k < allReps.length), ∀ u ∈ allReps.getD k [], u < n :=
        fun k hk u hu ↦ by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
            Option.getD_some] at hu
          rcases List.mem_append.1 (List.getElem_mem hk) with hs | hc
          · obtain ⟨e, he, heq⟩ := List.mem_map.1 hs; rw [← heq, List.mem_singleton] at hu
            subst hu; obtain ⟨hene, _, hein⟩ := hs2_wf e he
            exact (hein _
              (by rw [getLastD_eq_getLast_of_ne_nil hene]; exact List.getLast_mem hene)).1
          · obtain ⟨pr, hpr, heq⟩ := List.mem_map.1 hc
            obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 hpr; rw [← heq] at hu
            exact ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.1 u hu).2
      cases hcomp : netIsComplete n m net y z <;> rw [hcomp] at hopt
      · simp only [Bool.false_eq_true, ↓reduceIte] at hopt
        cases hf : netFindTwoFan n m net y z with
        | none => rw [hf] at hopt; cases hopt
        | some ab =>
          rw [hf] at hopt; dsimp only at hopt
          by_cases h1 : y < z
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hopt
            exact hopt ▸ (rawTwoFanPoly_spec h1 (hrn j hj z hz) _ _).1
          · by_cases h2 : z < y
            · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hopt
              exact hopt ▸ (rawTwoFanPoly_spec h2 (hrn i hi y hy) _ _).1
            · simp [h1, h2] at hopt
      · simp only [↓reduceIte] at hopt; cases hopt
  have hGe : dualDiscGB Γ C = ((buildRawAllGB D n net).map (rawToMvPoly n)).toFinset := by
    have hreps_eq : (buildCPCBlks n m net).map Prod.fst =
        (cpcRawClasses n m net).map fun xi ↦ (cpcColumnSplit n m net xi).2 := by
      simp [buildCPCBlks_eq_map, List.map_map, Function.comp_def]
    rw [dualDiscGB_eq_toFinset, dualDiscRawGB_eq_ite]
    have hri1 : (instanceToRaw Γ C).1 = n := rfl
    have hne_b' : netHasEmptyDom n m net = false := hne_b
    simp only [hno_emp, hri1, hn0, show D.card = m from rfl, hm0,
      show stabilizePC m (langProjTable Γ) (instanceToRaw Γ C) = net from rfl, hne_b',
      Bool.false_eq_true, ↓reduceIte]
    simpa [buildRawAllGB, hreps_eq, m, dl] using canonRawBasis_toFinset_eq hall_wf
  exact ⟨hGe, fun g hg ↦ ⟨hall_wf g hg, hGe ▸ List.mem_toFinset.2 (List.mem_map_of_mem hg)⟩⟩

/-- Exact soundness and representative-coverage specification of `buildLinSubTable`. -/
theorem buildLinSubTable_spec {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (C : Instance Γ)
    (hno_emp : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = false)
    (hn0 : C.numVars ≠ 0) (hm0 : D.card ≠ 0)
    (hne_b : netHasEmptyDom C.numVars D.card (pcNet D C) = false) :
    (∀ e ∈ buildLinSubTable (domList D) C.numVars D.card (pcNet D C), ∃ hjn : e.1 < C.numVars,
      RawPoly.WF C.numVars e.2.1 ∧ RawPoly.WF C.numVars e.2.2 ∧
      rawToMvPoly C.numVars e.2.1 ∈ dualDiscGB Γ C ∧ rawToMvPoly C.numVars e.2.1 ≠ 0 ∧
      _root_.MonomialOrder.degLex.degree (rawToMvPoly C.numVars e.2.1) =
        Finsupp.single ⟨e.1, hjn⟩ 1 ∧
      monomial (rawToMonom C.numVars [e.1]) (1 : ℚ) =
        rawToMvPoly C.numVars e.2.1 + rawToMvPoly C.numVars e.2.2 ∧
      (∀ s ∈ e.2.2, s.1.length ≤ 1 ∧ (∀ u ∈ s.1, u ∈ repVarSet C.numVars D.card (pcNet D C)) ∧
        _root_.MonomialOrder.degLex.toSyn (rawToMonom C.numVars s.1) ≤
          _root_.MonomialOrder.degLex.toSyn (rawToMonom C.numVars [e.1]))) ∧
    (∀ v < C.numVars,
      ((buildLinSubTable (domList D) C.numVars D.card (pcNet D C)).find? fun e ↦ e.1 == v) =
        none → v ∈ repVarSet C.numVars D.card (pcNet D C)) := by
  set n := C.numVars; set m := D.card; set dl := domList D
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  obtain ⟨_, hraw_mem⟩ := buildRawAllGB_wf_and_eq hΓ C hno_emp hn0 hm0 hne_b
  obtain ⟨_, hpc, hdom_eq, _, _⟩ := (stabilizePC_exact hΓ C (Or.inr hno_emp)).2.2 hne_b
  have hdom_ne : ∀ p : Fin n, (netDom n net p).Nonempty := fun p ↦ (hdom_eq p).1
  obtain ⟨hs2_wf, hs2_cov, _, _⟩ := buildPermClasses_spec 2 2 hpc hdom_ne
  obtain ⟨hcpc_wf, hcpc_cov, _, _⟩ := buildPermClasses_spec 3 0 hpc hdom_ne
  have hsingle_wf : ∀ {a : ℕ}, a < n → RawMonom.WF n [a] := fun ha ↦
    ⟨List.pairwise_singleton _ _, fun x hx ↦ (List.mem_singleton.1 hx) ▸ ha⟩
  have hlt_single : ∀ {a b : ℕ} (hab : a < b) (hbn : b < n),
      _root_.MonomialOrder.degLex.toSyn (rawToMonom n [b]) <
        _root_.MonomialOrder.degLex.toSyn (rawToMonom n [a]) := fun {a b} hab hbn ↦
    (rawMonomLt_iff_degLex_lt (hsingle_wf hbn) (hsingle_wf (hab.trans hbn))).1
      (rawMonomLt_singleton hab)
  have hlt_nil : ∀ {a : ℕ} (han : a < n),
      _root_.MonomialOrder.degLex.toSyn (rawToMonom n []) <
        _root_.MonomialOrder.degLex.toSyn (rawToMonom n [a]) := fun {a} han ↦
    (rawMonomLt_iff_degLex_lt ⟨.nil, by simp⟩ (hsingle_wf han)).1
      (rawMonomLt_of_length_lt (by simp))
  have hsingle_m : ∀ (a : ℕ) (ha : a < n), rawToMonom n [a] = Finsupp.single ⟨a, ha⟩ 1 :=
    fun _ ha ↦ rawToMonom_singleton ha
  refine ⟨fun e he ↦ ?_, fun v hvn hnone ↦ ?_⟩
  · rcases List.mem_append.1 he with h12 | h3
    · rcases List.mem_append.1 h12 with h1 | h2
      · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h1
        have hpa' := hpa
        simp only [singletonRawVars_eq_map_filter, List.mem_map, List.mem_filter,
          List.mem_range] at hpa'
        obtain ⟨p, ⟨hpn, _⟩, rfl⟩ := hpa'
        set a := dl.getD ((netDomIndices n m net p).headD 0) 0
        obtain ⟨hgw, hgm, ⟨tl, hgc⟩, _⟩ := rawDomainPoly_spec hpn [a]
        obtain ⟨htw, htm⟩ := rawPolyConst_spec n a
        have hg_all : rawDomainPoly p [a] ∈ buildRawAllGB D n net :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem hpa)))
        obtain ⟨hgnz, hgd, _, _⟩ := rawToMvPoly_cons_leading (hgc ▸ hgw)
        dsimp only
        refine ⟨hpn, hgw, htw, (hraw_mem _ hg_all).2, by rwa [hgc],
          by rw [hgc, hgd]; exact hsingle_m p hpn,
          by rw [hgm, htm, hsingle_m p hpn]; simp [X], fun s hs ↦ ?_⟩
        rw [rawPolyConst_eq_ite] at hs; split_ifs at hs
        · cases hs
        · rw [List.mem_singleton.1 hs]; exact ⟨by simp, by simp, (hlt_nil hpn).le⟩
      · obtain ⟨ec, hec, hje⟩ := List.mem_flatMap.1 h2
        obtain ⟨j, hjf, rfl⟩ := List.mem_map.1 hje
        obtain ⟨hjec, hjne_b⟩ := List.mem_filter.1 hjf
        obtain ⟨hene, hes, hein⟩ := hs2_wf ec hec
        set r := ec.getLastD 0
        have hrm : r ∈ ec := by
          rw [show r = ec.getLast hene from getLastD_eq_getLast_of_ne_nil hene]
          exact List.getLast_mem hene
        have hrn := (hein r hrm).1
        have hjr : j < r := by
          have hjne := of_decide_eq_true hjne_b
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hjec
          have hrl : r = ec[ec.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hene) (by omega)) :=
            (getLastD_eq_getLast_of_ne_nil hene).trans (List.getLast_eq_getElem hene)
          change ec[idx] ≠ r at hjne
          rw [hrl] at hjne ⊢
          exact List.pairwise_iff_getElem.1 hes idx _ hidx _
            (lt_of_le_of_ne (Nat.le_sub_one_of_lt hidx) fun h ↦ hjne (by simp [h]))
        have hjn := hjr.trans hrn
        set sr := netDomIndices n m net r
        set b1 := dl.getD (sr.getD 0 0) 0; set b2 := dl.getD (sr.getD 1 0) 0
        set a1 := dl.getD (netPermPartner n m net r j (sr.getD 0 0)) 0
        set a2 := dl.getD (netPermPartner n m net r j (sr.getD 1 0)) 0
        have hg_all : rawLinePoly j r a1 b1 a2 b2 ∈ buildRawAllGB D n net :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨ec, hec, List.mem_cons_of_mem _ (List.mem_map_of_mem hjf)⟩)))
        obtain ⟨hgw, hgG⟩ := hraw_mem _ hg_all
        set α := (a2 - a1) / (b2 - b1); set β := a1 - α * b1
        have hrw : RawMonom.WF n [r] := hsingle_wf hrn
        have hjw : RawMonom.WF n [j] := hsingle_wf hjn
        obtain ⟨hw1, hm1⟩ := rawPolyMonom_spec hrw α
        obtain ⟨hw2, hm2⟩ := rawPolyConst_spec n β
        obtain ⟨htw, htm⟩ := rawPolyAdd_spec hw1 hw2
        have hg_mv : rawToMvPoly n (rawLinePoly j r a1 b1 a2 b2) =
            X ⟨j, hjn⟩ - MvPolynomial.C α * X ⟨r, hrn⟩ - MvPolynomial.C β := by
          obtain ⟨wa, ma⟩ := rawPolyMonom_spec hjw 1
          obtain ⟨wb, mb⟩ := rawPolySub_spec wa hw1
          rw [rawLinePoly_eq_sub]; dsimp only
          rw [(rawPolySub_spec wb hw2).2, mb, ma, hm1, hm2, hsingle_m j hjn, hsingle_m r hrn]
          simp [X, C_mul_monomial]
        have hne_rj : Finsupp.single (⟨r, hrn⟩ : Fin n) 1 ≠ Finsupp.single ⟨j, hjn⟩ 1 := fun h ↦ by
          have hc := DFunLike.congr_fun h ⟨j, hjn⟩
          have hne_f : (⟨r, hrn⟩ : Fin n) ≠ ⟨j, hjn⟩ :=
            fun hf ↦ ne_of_lt hjr (congrArg Fin.val hf.symm)
          simp [hne_f] at hc
        have hne_0j : (0 : Fin n →₀ ℕ) ≠ Finsupp.single ⟨j, hjn⟩ 1 :=
          (Finsupp.single_ne_zero.2 one_ne_zero).symm
        have hcj : (rawToMvPoly n (rawLinePoly j r a1 b1 a2 b2)).coeff
            (Finsupp.single ⟨j, hjn⟩ 1) = 1 := by
          rw [hg_mv]; simp [coeff_X, coeff_C_mul, coeff_C, hne_rj, hne_0j]
        have hgnz : rawToMvPoly n (rawLinePoly j r a1 b1 a2 b2) ≠ 0 :=
          fun h0 ↦ one_ne_zero (by rw [← hcj, h0]; simp)
        have hgd : _root_.MonomialOrder.degLex.degree
            (rawToMvPoly n (rawLinePoly j r a1 b1 a2 b2)) = Finsupp.single ⟨j, hjn⟩ 1 := by
          apply _root_.MonomialOrder.degLex.toSyn.injective; apply le_antisymm
          · refine _root_.MonomialOrder.degLex.degree_le_iff.2 fun γ hγ ↦ ?_
            have hnz := mem_support_iff.1 hγ; rw [hg_mv] at hnz
            simp only [coeff_sub, coeff_X, coeff_C_mul, coeff_C] at hnz
            by_cases h1' : Finsupp.single (⟨j, hjn⟩ : Fin n) 1 = γ
            · rw [← h1']
            · by_cases h2' : Finsupp.single (⟨r, hrn⟩ : Fin n) 1 = γ
              · rw [← h2', ← hsingle_m r hrn, ← hsingle_m j hjn]; exact (hlt_single hjr hrn).le
              · by_cases h3' : (0 : Fin n →₀ ℕ) = γ
                · rw [← h3', ← rawToMonom_nil n, ← hsingle_m j hjn]
                  exact (hlt_nil hjn).le
                · simp [h1', h2', h3'] at hnz
          · exact _root_.MonomialOrder.degLex.le_degree
              (mem_support_iff.2 (hcj.symm ▸ one_ne_zero))
        have hr_rep : r ∈ repVarSet n m net :=
          ⟨[r], List.mem_append_left _ (List.mem_map_of_mem hec), List.mem_singleton_self r⟩
        dsimp only
        refine ⟨hjn, hgw, htw, hgG, hgnz, hgd,
          by rw [hg_mv, htm, hm1, hm2, hsingle_m j hjn, hsingle_m r hrn]
             simp only [X, C_mul_monomial, mul_one]; ring,
          fun s hs ↦ ?_⟩
        have hsm : s.1 = [r] ∨ s.1 = [] := by
          have hc := coeff_rawToMvPoly_of_wf htw (rawToMonom n s.1)
          rw [monomToRaw_rawToMonom (htw.1 s hs).1] at hc
          have hnz : (rawToMvPoly n (rawPolyAdd (rawPolyMonom [r] α) (rawPolyConst β))).coeff
              (rawToMonom n s.1) ≠ 0 := by
            cases hf : (rawPolyAdd (rawPolyMonom [r] α) (rawPolyConst β)).find?
                (fun x ↦ decide (x.1 = s.1)) with
            | none => exact absurd (List.find?_eq_none.1 hf s hs) (by simp)
            | some x => rw [hf] at hc; rw [hc]; exact (htw.1 x (List.mem_of_find?_eq_some hf)).2
          rw [htm, hm1, hm2] at hnz
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_C] at hnz
          by_cases h1' : rawToMonom n [r] = rawToMonom n s.1
          · exact Or.inl (by rw [← monomToRaw_rawToMonom (htw.1 s hs).1, ← h1',
              monomToRaw_rawToMonom hrw])
          · by_cases h2' : (0 : Fin n →₀ ℕ) = rawToMonom n s.1
            · exact Or.inr (by rw [← monomToRaw_rawToMonom (htw.1 s hs).1, ← h2',
                ← rawToMonom_nil n, monomToRaw_rawToMonom ⟨.nil, by simp⟩])
            · simp [h1', h2'] at hnz
        rcases hsm with hse | hse <;> rw [hse]
        · exact ⟨le_rfl, fun u hu ↦ (List.mem_singleton.1 hu) ▸ hr_rep, (hlt_single hjr hrn).le⟩
        · exact ⟨by simp, by simp, (hlt_nil hjn).le⟩
    · obtain ⟨xi, hxi, hjrm⟩ := List.mem_flatMap.1 h3
      obtain ⟨⟨j, r⟩, hjr, rfl⟩ := List.mem_map.1 hjrm
      have hxi_s : xi.Pairwise (· < ·) := (hcpc_wf xi hxi).2.1
      have hxi_lt : ∀ p ∈ xi, p < n := fun p hp ↦ ((hcpc_wf xi hxi).2.2 p hp).1
      have hsub_jr : r ∈ (cpcColumnSplit n m net xi).2 ∧ j < r := by
        rw [cpcColumnSplit_eq_pair] at hjr ⊢
        dsimp only at hjr ⊢
        obtain ⟨g, hgm, hjg⟩ := List.mem_flatMap.1 hjr
        obtain ⟨j', hjf, heq⟩ := List.mem_map.1 hjg
        injection heq with hje hre; rw [hje] at hjf
        obtain ⟨hjg_m, hjne_b⟩ := List.mem_filter.1 hjf
        have hjne : j ≠ g.getLastD 0 := of_decide_eq_true hjne_b
        have hg_sub : g.Pairwise (· < ·) ∧ ∀ q ∈ g, q ∈ xi := by
          have haux : ∀ ls : List ℕ, ∀ c ∈ ls.foldl
              (fun (gs : List (List ℕ)) p ↦ if gs.any (fun c ↦ decide (p ∈ c)) then gs
                else gs ++ [xi.filter fun q ↦ netIsIdentity n m net p q]) [],
              c.Pairwise (· < ·) ∧ ∀ q ∈ c, q ∈ xi := by
            intro ls; induction ls using List.reverseRecOn with
            | nil => simp
            | append_singleton rs p ih =>
              intro c hc; rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
              split_ifs at hc
              · exact ih c hc
              · rcases List.mem_append.1 hc with h | h
                · exact ih c h
                · rw [List.mem_singleton.1 h]
                  exact ⟨hxi_s.filter _, fun q hq ↦ (List.mem_filter.1 hq).1⟩
          exact haux xi g hgm
        have hgne : g ≠ [] := List.ne_nil_of_mem hjg_m
        have hr_last : r = g.getLast hgne := hre.symm.trans (getLastD_eq_getLast_of_ne_nil hgne)
        have hrm : r ∈ g := hr_last ▸ List.getLast_mem hgne
        have hrn' : r < n := hxi_lt r (hg_sub.2 r hrm)
        refine ⟨List.mem_filter.2 ⟨List.mem_range.2 hrn',
          List.any_eq_true.2 ⟨g, hgm, decide_eq_true
            ((getLastD_eq_getLast_of_ne_nil hgne).trans hr_last.symm)⟩⟩, ?_⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hjg_m
        have hrl : g.getLast hgne =
            g[g.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hgne) (by omega)) :=
          List.getLast_eq_getElem hgne
        rw [hre, hr_last, hrl] at hjne
        rw [hr_last, hrl]
        exact List.pairwise_iff_getElem.1 hg_sub.1 idx _ hidx _
          (lt_of_le_of_ne (Nat.le_sub_one_of_lt hidx) fun h ↦ hjne (by simp [h]))
      obtain ⟨hrY, hlt_jr⟩ := hsub_jr
      have hrn : r < n := ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.1 r hrY).2
      have hjn := hlt_jr.trans hrn
      have hg_all : [([j], (1 : ℚ)), ([r], (-1 : ℚ))] ∈ buildRawAllGB D n net :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
          ⟨xi, hxi, List.mem_append_right _ (List.mem_map_of_mem hjr)⟩))
      obtain ⟨hgw, hgG⟩ := hraw_mem _ hg_all
      obtain ⟨hgnz, hgd, _, _⟩ := rawToMvPoly_cons_leading hgw
      have hr_rep : r ∈ repVarSet n m net := ⟨(cpcColumnSplit n m net xi).2,
        List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map_of_mem hxi, rfl⟩), hrY⟩
      have hrw : RawMonom.WF n [r] :=
        ⟨List.pairwise_singleton _ _, fun u hu ↦ by rw [List.mem_singleton.1 hu]; exact hrn⟩
      refine ⟨hjn, hgw,
        ⟨fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨hrw, one_ne_zero⟩,
          List.pairwise_singleton _ _⟩, hgG, hgnz,
        by rw [hgd]; exact hsingle_m j hjn,
        by simp [rawToMvPoly_cons, rawToMvPoly_nil], fun s hs ↦ ?_⟩
      rw [List.mem_singleton.1 hs]
      exact ⟨le_rfl, fun u hu ↦ (List.mem_singleton.1 hu) ▸ hr_rep, (hlt_single hlt_jr hrn).le⟩
  · have hmiss : ∀ e ∈ buildLinSubTable dl n m net, e.1 ≠ v := fun e he heq ↦ by
      simpa [beq_iff_eq, heq] using List.find?_eq_none.1 hnone e he
    set sz := (netDomIndices n m net v).length
    have hsz1 : 1 ≤ sz := by
      obtain ⟨x, hx⟩ := hdom_ne ⟨v, hvn⟩
      exact List.length_pos_of_mem ((mem_netDomIndices_iff ⟨v, hvn⟩ (domToIdx x).1).2
        ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩)
    by_cases h1 : sz = 1
    · exfalso; refine hmiss (v, _)
        (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨(v, (netDomIndices n m net v).headD 0),
          List.mem_map.2 ⟨v, List.mem_filter.2
            ⟨List.mem_range.2 hvn, beq_iff_eq.2 h1⟩, rfl⟩, rfl⟩))) rfl
    · by_cases h2 : sz = 2
      · have h2' : (netDomIndices C.numVars D.card net v).length = 2 := h2
        obtain ⟨ec, hec, hvec⟩ := hs2_cov v ⟨hvn, by rw [h2'], Or.inr (by rw [h2'])⟩
        by_cases hvr : v = ec.getLastD 0
        · exact ⟨[ec.getLastD 0], List.mem_append_left _ (List.mem_map_of_mem hec), by simp [hvr]⟩
        · exfalso; exact hmiss (v, _) (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨ec, hec, List.mem_map.2
              ⟨v, List.mem_filter.2 ⟨hvec, decide_eq_true hvr⟩, rfl⟩⟩))) rfl
      · have h3' : 3 ≤ (netDomIndices C.numVars D.card net v).length := by change 3 ≤ sz; omega
        obtain ⟨xi, hxi, hvxi⟩ := hcpc_cov v ⟨hvn, h3', Or.inl rfl⟩
        rcases (cpcClassRawGB_spec hΓ C hne_b hxi).2.2.2.2.2.1 v hvxi with
          hvY | ⟨r, _, hjr, _, _⟩
        · exact ⟨(cpcColumnSplit n m net xi).2,
            List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map_of_mem hxi, rfl⟩), hvY⟩
        · exfalso; exact hmiss (v, _) (List.mem_append_right _
            (List.mem_flatMap.2 ⟨xi, hxi, List.mem_map.2 ⟨(v, r), hjr, rfl⟩⟩)) rfl

/-- Term-elimination pairs `(residual, cert)` produced by Stage 1 on `inp`. -/
noncomputable abbrev stage1ElimPairs {D : Finset ℚ} {Γ : Language D} (d : ℕ) (inp : IMPdInput Γ d) :
    List (RawPoly × RawCert) :=
  (mvPolyToRaw inp.poly).map
    (elimLinTerm d (buildLinSubTable (domList D) inp.inst.numVars D.card (pcNet D inp.inst)))

/-- Exact soundness, representative-support, degree, and certificate validity of Stage 1. -/
theorem stage1_elim_spec {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (d : ℕ) (inp : IMPdInput Γ d)
    (hno_emp : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ inp.inst) = false)
    (hn0 : inp.inst.numVars ≠ 0) (hm0 : D.card ≠ 0)
    (hne_b : netHasEmptyDom inp.inst.numVars D.card (pcNet D inp.inst) = false) :
    RawPoly.WF inp.inst.numVars (((stage1ElimPairs d inp).map Prod.fst).foldl rawPolyAdd []) ∧
    (∀ t ∈ ((stage1ElimPairs d inp).map Prod.fst).foldl rawPolyAdd [],
      t.1.length ≤ d ∧
      (∀ u ∈ t.1, u ∈ repVarSet inp.inst.numVars D.card (pcNet D inp.inst)) ∧
      (inp.poly ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom inp.inst.numVars t.1) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree inp.poly))) ∧
    (inp.poly = 0 → ((stage1ElimPairs d inp).map Prod.snd).flatten = []) ∧
    RawCertValid (dualDiscGB Γ inp.inst) inp.poly ((stage1ElimPairs d inp).map Prod.snd).flatten ∧
    inp.poly =
      rawToMvPoly inp.inst.numVars (((stage1ElimPairs d inp).map Prod.fst).foldl rawPolyAdd []) +
        rawCertEval inp.inst.numVars ((stage1ElimPairs d inp).map Prod.snd).flatten := by
  set C := inp.inst; set n := C.numVars; set f := inp.poly; set G := dualDiscGB Γ C
  set net := stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)
  set linTbl := buildLinSubTable (domList D) n D.card net
  set repVars := repVarSet n D.card net
  set rf := mvPolyToRaw f
  have hrf_wf : RawPoly.WF n rf := mvPolyToRaw_wf f
  have hrf_mv : rawToMvPoly n rf = f := rawToMvPoly_mvPolyToRaw f
  have hrf_supp : ∀ t ∈ rf, rawToMonom n t.1 ∈ f.support := fun t ht ↦ by
    rw [mem_support_iff, ← hrf_mv, ← rawPolyCoeff_spec hrf_wf (hrf_wf.1 t ht).1,
      (rawPolyCoeff_of_mem hrf_wf ht).1]
    exact (hrf_wf.1 t ht).2
  have hrf_deg : ∀ t ∈ rf, t.1.length ≤ d := fun t ht ↦ by
    have hle := (le_totalDegree (hrf_supp t ht)).trans inp.totalDegree_le
    rw [Finsupp.sum, ← Finsupp.degree_apply, degree_rawToMonom (hrf_wf.1 t ht).1] at hle
    exact hle
  have hrf_syn : ∀ t ∈ rf, f ≠ 0 →
      _root_.MonomialOrder.degLex.toSyn (rawToMonom n t.1) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f) :=
    fun t ht _ ↦ _root_.MonomialOrder.degLex.le_degree (hrf_supp t ht)
  have hlinTbl := buildLinSubTable_spec hΓ C hno_emp hn0 hm0 hne_b
  have helim1 : ∀ t ∈ rf,
      let res := elimLinTerm d linTbl t
      RawPoly.WF n res.1 ∧
      (∀ s ∈ res.1, s.1.length ≤ d ∧ (∀ u ∈ s.1, u ∈ repVars) ∧
        _root_.MonomialOrder.degLex.toSyn (rawToMonom n s.1) ≤
          _root_.MonomialOrder.degLex.toSyn (rawToMonom n t.1)) ∧
      RawCertValid G f res.2 ∧
      monomial (rawToMonom n t.1) t.2 = rawToMvPoly n res.1 + rawCertEval n res.2 := by
    intro t ht
    obtain ⟨htw, htnz⟩ := hrf_wf.1 t ht
    have htd := hrf_deg t ht
    rw [elimLinTerm_eq_foldl, Nat.min_eq_left htd]
    let step1 : RawPoly × RawCert → ℕ → RawPoly × RawCert := fun st i ↦
      let v := t.1.getD i 0; let suff := t.1.drop (i + 1)
      match linTbl.find? (fun e ↦ e.1 == v) with
      | none => (rawPolyMonomMul 1 [v] st.1, st.2)
      | some e =>
          let cof := rawPolyMonomMul 1 suff st.1
          (rawPolyMulSmall st.1 e.2.2,
            if cof.isEmpty then st.2 else st.2 ++ [(cof, e.2.1)])
    have hinv1 : ∀ j, j ≤ t.1.length →
        let st := (List.range j).foldl step1 (rawPolyConst t.2, [])
        RawPoly.WF n st.1 ∧
        (∀ s ∈ st.1, s.1.length ≤ j ∧ (∀ u ∈ s.1, u ∈ repVars) ∧
          _root_.MonomialOrder.degLex.toSyn (rawToMonom n s.1) ≤
            _root_.MonomialOrder.degLex.toSyn (rawToMonom n (t.1.take j))) ∧
        RawCertValid G f st.2 ∧
        monomial (rawToMonom n t.1) t.2 =
          rawToMvPoly n st.1 * monomial (rawToMonom n (t.1.drop j)) 1 +
            rawCertEval n st.2 := by
      intro j; induction j with
      | zero =>
        intro _; simp only [List.range_zero, List.foldl_nil, List.take_zero, List.drop_zero]
        refine ⟨(rawPolyConst_spec n t.2).1, fun s hs ↦ ?_, by simp [RawCertValid], ?_⟩
        · simp only [rawPolyConst_of_ne htnz, List.mem_singleton] at hs
          rw [hs]; exact ⟨le_rfl, by simp, le_rfl⟩
        · rw [(rawPolyConst_spec n t.2).2, C_mul_monomial, mul_one]; simp [rawCertEval]
      | succ j ih =>
        intro hj
        have hjl : j < t.1.length := Nat.lt_of_succ_le hj
        obtain ⟨hpw, hpb, hcv, hfe⟩ := ih (Nat.le_of_succ_le hj)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set p := ((List.range j).foldl step1 (rawPolyConst t.2, [])).1
        set cacc := ((List.range j).foldl step1 (rawPolyConst t.2, [])).2
        set v := t.1[j]
        have hvg : t.1.getD j 0 = v := by
          simp [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
        have hvn : v < n := htw.2 v (List.getElem_mem hjl)
        have hvw : RawMonom.WF n [v] :=
          ⟨List.pairwise_singleton _ _, fun x hx ↦ (List.mem_singleton.1 hx) ▸ hvn⟩
        have htk_eq : rawToMonom n (t.1.take (j + 1)) =
            rawToMonom n (t.1.take j) + rawToMonom n [v] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some,
            rawToMonom_append]
        have hdr_eq : monomial (rawToMonom n (t.1.drop j)) (1 : ℚ) =
            monomial (rawToMonom n [v]) 1 * monomial (rawToMonom n (t.1.drop (j + 1))) 1 := by
          have hd : t.1.drop j = [v] ++ t.1.drop (j + 1) := by
            rw [List.drop_eq_getElem_cons hjl]; rfl
          rw [hd, rawToMonom_append, monomial_mul_monomial, mul_one]
        have hsuff_wf : RawMonom.WF n (t.1.drop (j + 1)) :=
          ⟨htw.1.sublist (List.drop_sublist _ _), fun x hx ↦ htw.2 x (List.mem_of_mem_drop hx)⟩
        have hfull_m : rawToMonom n (t.1.take j) + rawToMonom n [v] +
            rawToMonom n (t.1.drop (j + 1)) = rawToMonom n t.1 := by
          rw [← htk_eq, ← rawToMonom_append, List.take_append_drop]
        dsimp only [step1]; rw [hvg]
        cases hf : linTbl.find? (fun e ↦ e.1 == v) with
        | none =>
          have hvr : v ∈ repVars := hlinTbl.2 v hvn hf
          obtain ⟨hmw, hmm⟩ := rawPolyMonomMul_spec (1 : ℚ) hvw hpw
          refine ⟨hmw, fun s hs ↦ ?_, hcv, ?_⟩
          · rw [rawPolyMonomMul_of_ne one_ne_zero] at hs
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
            obtain ⟨_, hmu_l, hmu_m⟩ := rawMonomMul_spec hvw (hpw.1 u hu).1
            refine ⟨by dsimp only; rw [List.length_singleton] at hmu_l; have := (hpb u hu).1; omega,
              fun w hw ↦ ?_, ?_⟩
            · rcases mem_rawMonomMul_or hvw (hpw.1 u hu).1 hw with h1 | h2
              exacts [(List.mem_singleton.1 h1) ▸ hvr, (hpb u hu).2.1 w h2]
            · rw [hmu_m, htk_eq, add_comm (rawToMonom n [v]), map_add, map_add]
              exact add_le_add_left (hpb u hu).2.2 _
          · dsimp only
            rw [hfe, hdr_eq, hmm]; ring
        | some e =>
          have hve : e.1 = v :=
            beq_iff_eq.1 (List.find?_some (p := fun e : ℕ × RawPoly × RawPoly ↦ e.1 == v) hf)
          obtain ⟨_, hgw, htvw, hgG, hgnz, hgd, hv_split, htv_s⟩ :=
            hlinTbl.1 e (List.mem_of_find?_eq_some hf)
          set cof := rawPolyMonomMul 1 (t.1.drop (j + 1)) p
          obtain ⟨hcw, hcm⟩ := rawPolyMonomMul_spec (1 : ℚ) hsuff_wf hpw
          let terms := e.2.2.map fun q ↦ rawPolyMonomMul q.2 q.1 p
          let Pms : RawMonom → Prop := fun m0 ↦ m0.length ≤ j + 1 ∧ (∀ u ∈ m0, u ∈ repVars) ∧
            _root_.MonomialOrder.degLex.toSyn (rawToMonom n m0) ≤
              _root_.MonomialOrder.degLex.toSyn (rawToMonom n (t.1.take (j + 1)))
          have hterms_s : ∀ r0 ∈ terms, RawPoly.WF n r0 ∧ ∀ s ∈ r0, Pms s.1 := by
            intro r0 hr0; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr0
            obtain ⟨hqw, _⟩ := htvw.1 q hq
            obtain ⟨hql, hqr, hqsyn⟩ := htv_s q hq
            refine ⟨(rawPolyMonomMul_spec q.2 hqw hpw).1, fun s hs ↦ ?_⟩
            rw [rawPolyMonomMul_eq_ite] at hs; split_ifs at hs
            · cases hs
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
              obtain ⟨_, hml, hmm⟩ := rawMonomMul_spec hqw (hpw.1 u hu).1
              refine ⟨by dsimp only; have := (hpb u hu).1; omega, fun w hw ↦ ?_, ?_⟩
              · rcases mem_rawMonomMul_or hqw (hpw.1 u hu).1 hw with h1 | h2
                exacts [hqr w h1, (hpb u hu).2.1 w h2]
              · rw [hmm, htk_eq, add_comm (rawToMonom n q.1), map_add, map_add, ← hve]
                exact add_le_add (hpb u hu).2.2 hqsyn
          have hfld : terms.foldl rawPolyAdd [] = rawPolyMulSmall p e.2.2 := by
            dsimp only [terms]; rw [rawPolyMulSmall_eq_foldl, List.foldl_map]
          obtain ⟨hmsw, hmss, hmsm⟩ := foldl_rawPolyAdd_spec [] terms Pms
            ⟨by simp, .nil⟩ (by simp) hterms_s
          rw [hfld] at hmsw hmss hmsm
          have hms_eq : rawToMvPoly n (rawPolyMulSmall p e.2.2) =
              rawToMvPoly n p * rawToMvPoly n e.2.2 := by
            have hms_step : ∀ q ∈ e.2.2,
                rawToMvPoly n (rawPolyMonomMul q.2 q.1 p) =
                  rawToMvPoly n p * monomial (rawToMonom n q.1) q.2 := fun q hq ↦ by
              rw [(rawPolyMonomMul_spec q.2 (htvw.1 q hq).1 hpw).2, mul_comm]
            have hsum_e : rawToMvPoly n e.2.2 =
                (e.2.2.map fun q ↦ monomial (rawToMonom n q.1) q.2).sum :=
              rawToMvPoly_eq_sum_map n e.2.2
            rw [hmsm, rawToMvPoly_nil, zero_add, hsum_e, mul_list_sum]
            dsimp only [terms]
            rw [List.map_map, List.map_map]
            exact congrArg List.sum (List.map_congr_left hms_step)
          have hcv' : RawCertValid G f
              (if cof.isEmpty then cacc else cacc ++ [(cof, e.2.1)]) ∧
              rawCertEval n (if cof.isEmpty then cacc else cacc ++ [(cof, e.2.1)]) =
                rawCertEval n cacc + rawToMvPoly n cof * rawToMvPoly n e.2.1 := by
            cases hce : cof.isEmpty
            · have hcnz : rawToMvPoly n cof ≠ 0 := fun h0 ↦ by
                have hc0 := rawToMvPoly_injective hcw ⟨by simp, .nil⟩
                  (by simpa [rawToMvPoly_nil] using h0)
                have htr : cof.isEmpty = true := List.isEmpty_iff.2 hc0
                rw [hce] at htr; cases htr
              refine ⟨fun x hx ↦ ?_, by
                simp only [Bool.false_eq_true, ↓reduceIte, rawCertEval,
                  List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]⟩
              rcases List.mem_append.1 hx with h1 | h2
              · exact hcv x h1
              · rw [List.mem_singleton.1 h2]
                refine ⟨hcw, hgw, hgG, hcnz, hgnz, fun hfnz ↦ ?_⟩
                rw [_root_.MonomialOrder.degLex.degree_mul hcnz hgnz, hgd, map_add]
                have hc_syn : _root_.MonomialOrder.degLex.toSyn
                    (_root_.MonomialOrder.degLex.degree (rawToMvPoly n cof)) ≤
                    _root_.MonomialOrder.degLex.toSyn
                      (rawToMonom n (t.1.take j) + rawToMonom n (t.1.drop (j + 1))) := by
                  refine _root_.MonomialOrder.degLex.degree_le_iff.2 fun γ hγ ↦ ?_
                  have hc := coeff_rawToMvPoly_of_wf hcw γ
                  cases hfc : cof.find? (fun x ↦ decide (x.1 = monomToRaw γ)) with
                  | none => rw [hfc] at hc; exact absurd hc (mem_support_iff.1 hγ)
                  | some s =>
                    have hsm := List.mem_of_find?_eq_some hfc
                    have hse : γ = rawToMonom n s.1 := by
                      have hfb : s.1 = monomToRaw γ := by simpa using List.find?_some hfc
                      rw [← rawToMonom_monomToRaw γ, hfb]
                    dsimp only [cof] at hsm
                    rw [rawPolyMonomMul_of_ne one_ne_zero] at hsm
                    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hsm
                    rw [hse, (rawMonomMul_spec hsuff_wf (hpw.1 u hu).1).2.2,
                      add_comm (rawToMonom n (t.1.drop (j + 1))), map_add, map_add]
                    exact add_le_add_left (hpb u hu).2.2 _
                have hsv : ∀ he1 : e.1 < n,
                    Finsupp.single (⟨e.1, he1⟩ : Fin n) 1 = rawToMonom n [v] := fun he1 ↦ by
                  have hfe : (⟨e.1, he1⟩ : Fin n) = ⟨v, hvn⟩ := Fin.ext hve
                  rw [hfe, rawToMonom_singleton hvn]
                refine (add_le_add_left hc_syn _).trans ?_
                rw [hsv, ← map_add, show rawToMonom n (t.1.take j) +
                  rawToMonom n (t.1.drop (j + 1)) + rawToMonom n [v] = rawToMonom n t.1 by
                  rw [← hfull_m]; abel]
                exact hrf_syn t ht hfnz
            · have hc0 : rawToMvPoly n cof = 0 := by
                rw [List.isEmpty_iff.1 hce, rawToMvPoly_nil]
              exact ⟨hcv, by simp [hc0]⟩
          refine ⟨hmsw, hmss, hcv'.1, ?_⟩
          rw [hcv'.2, hms_eq, hcm, hfe, hdr_eq, ← hve, hv_split]; ring
    obtain ⟨hw, hb, hcv, hfe⟩ := hinv1 t.1.length le_rfl
    simp only [List.take_length, List.drop_length] at hb hfe
    rw [show monomial (rawToMonom n []) (1 : ℚ) = 1 by simp [rawToMonom_nil], mul_one] at hfe
    exact ⟨hw, fun s hs ↦ ⟨(hb s hs).1.trans htd, (hb s hs).2⟩, hcv, hfe⟩
  set s1 := rf.map (elimLinTerm d linTbl)
  obtain ⟨hc0w, hc0b, hc0m⟩ := foldl_rawPolyAdd_spec [] (s1.map Prod.fst)
    (fun m0 ↦ m0.length ≤ d ∧ (∀ u ∈ m0, u ∈ repVars) ∧
      (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n m0) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)))
    ⟨by simp, .nil⟩ (by simp)
    fun p hp ↦ by
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hpr
      obtain ⟨hw, hb, _, _⟩ := helim1 t ht
      exact ⟨hw, fun s hs ↦ ⟨(hb s hs).1, (hb s hs).2.1,
        fun hfnz ↦ (hb s hs).2.2.trans (hrf_syn t ht hfnz)⟩⟩
  refine ⟨hc0w, hc0b,
    fun hf0 ↦ by
      have hrf0 : rf = [] := rawToMvPoly_injective hrf_wf ⟨by simp, .nil⟩
        (by rw [hrf_mv, hf0, rawToMvPoly_nil])
      change ((rf.map _).map Prod.snd).flatten = []
      rw [hrf0]; rfl,
    fun e he ↦ ?_, ?_⟩
  · obtain ⟨c, hcm, het⟩ := List.mem_flatten.1 he
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hcm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hpr
    exact (helim1 t ht).2.2.1 e het
  · rw [hc0m, rawCertEval_flatten, rawToMvPoly_nil, zero_add]
    change f = ((s1.map Prod.fst).map (rawToMvPoly n)).sum +
      ((s1.map Prod.snd).map (rawCertEval n)).sum
    rw [← hrf_mv, rawToMvPoly_eq_sum_map n rf]
    dsimp only [s1]
    rw [List.map_map, List.map_map, List.map_map, List.map_map, list_sum_map_add]
    dsimp only [Function.comp_def]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ (helim1 t ht).2.2.2)

/-- Exact decomposition specification of `splitMonomOnY Y τ`. -/
theorem splitMonomOnY_spec {n : ℕ} {Y : List ℕ} (hYs : Y.Pairwise (· < ·))
    (hYn : ∀ y ∈ Y, y < n) {τ : RawMonom} (hτ : RawMonom.WF n τ) :
    RawMonom.WF Y.length (splitMonomOnY Y τ).1 ∧ RawMonom.WF n (splitMonomOnY Y τ).2 ∧
    (∀ u ∈ (splitMonomOnY Y τ).2, u ∈ τ ∧ u ∉ Y) ∧
    (splitMonomOnY Y τ).1.length + (splitMonomOnY Y τ).2.length = τ.length ∧
    rawToMonom n (embedRawMonom Y (splitMonomOnY Y τ).1) + rawToMonom n (splitMonomOnY Y τ).2 =
      rawToMonom n τ ∧
    rawToMonom Y.length (splitMonomOnY Y τ).1 = restrictMonom Y (rawToMonom n τ) := by
  have hget : ∀ (i : ℕ) (hi : i < Y.length), Y.getD i 0 = Y[i] := fun i hi ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hfindY : ∀ v, (v ∈ Y → ∃ i, ∃ hi : i < Y.length,
      ((List.range Y.length).find? fun k ↦ Y.getD k 0 == v) = some i ∧ Y[i] = v) ∧
      (v ∉ Y → ((List.range Y.length).find? fun k ↦ Y.getD k 0 == v) = none) := fun v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ List.find?_eq_none.2 fun k hk h ↦ hv ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      cases hf : (List.range Y.length).find? (fun k ↦ Y.getD k 0 == Y[i]) with
      | none =>
        have hno := List.find?_eq_none.1 hf i (List.mem_range.2 hi)
        rw [hget i hi] at hno; simp at hno
      | some k =>
        have hkm := List.mem_range.1 (List.mem_of_find?_eq_some hf)
        have hke : Y[k] = Y[i] := by
          have h1 := List.find?_some hf; rwa [hget k hkm, beq_iff_eq] at h1
        exact ⟨k, hkm, rfl, hke⟩
    · have hk' := List.mem_range.1 hk
      rw [hget k hk', beq_iff_eq] at h
      exact h ▸ List.getElem_mem hk'
  have hloc_wf : RawMonom.WF Y.length (splitMonomOnY Y τ).1 := by
    refine ⟨?_, fun i hi ↦ by
      obtain ⟨_, _, hf⟩ := List.mem_filterMap.1 hi
      exact List.mem_range.1 (List.mem_of_find?_eq_some hf)⟩
    have hpw := hτ.1; clear hτ
    induction τ with
    | nil => exact .nil
    | cons v vs ih =>
      obtain ⟨hv, hvs⟩ := List.pairwise_cons.1 hpw
      rw [splitMonomOnY_eq_pair]
      simp only [List.filterMap_cons]
      cases hfv : (List.range Y.length).find? (fun k ↦ Y.getD k 0 == v) with
      | none => exact ih hvs
      | some i =>
        have hi := List.mem_range.1 (List.mem_of_find?_eq_some hfv)
        have hvi : Y[i] = v := by
          have h1 := List.find?_some hfv; rwa [hget i hi, beq_iff_eq] at h1
        refine List.pairwise_cons.2 ⟨fun j hj ↦ ?_, ih hvs⟩
        obtain ⟨w, hw, hfw⟩ := List.mem_filterMap.1 hj
        have hj' := List.mem_range.1 (List.mem_of_find?_eq_some hfw)
        have hwj : Y[j] = w := by
          have h2 := List.find?_some hfw; rwa [hget j hj', beq_iff_eq] at h2
        by_contra hgt
        exact not_lt_of_ge (hvi.trans_le ((hv w hw).trans_eq hwj.symm))
          (List.pairwise_iff_getElem.1 hYs j i hj' hi (lt_of_not_ge hgt))
  have hout_wf : RawMonom.WF n (splitMonomOnY Y τ).2 :=
    ⟨hτ.1.filter _, fun u hu ↦ hτ.2 u (List.mem_filter.1 hu).1⟩
  have hout_mem : ∀ u ∈ (splitMonomOnY Y τ).2, u ∈ τ ∧ u ∉ Y := fun u hu ↦ by
    obtain ⟨huτ, hna⟩ := List.mem_filter.1 hu
    refine ⟨huτ, fun huY ↦ ?_⟩
    have ha : (Y.any fun y ↦ y == u) = true := List.any_eq_true.2 ⟨u, huY, by simp⟩
    rw [ha] at hna; simp at hna
  have hlen_m : (splitMonomOnY Y τ).1.length + (splitMonomOnY Y τ).2.length = τ.length ∧
      rawToMonom n (embedRawMonom Y (splitMonomOnY Y τ).1) +
        rawToMonom n (splitMonomOnY Y τ).2 = rawToMonom n τ := by
    clear hloc_wf hout_wf hout_mem hτ
    induction τ with
    | nil => simp [splitMonomOnY_eq_pair, embedRawMonom_nil, rawToMonom_nil]
    | cons v vs ih =>
      have hvc : v :: vs = [v] ++ vs := rfl
      by_cases hv : v ∈ Y
      · obtain ⟨i, hi, hfi, hvi⟩ := (hfindY v).1 hv
        have hany : (Y.any fun y ↦ y == v) = true := List.any_eq_true.2 ⟨v, hv, by simp⟩
        have hl1 : (splitMonomOnY Y (v :: vs)).1 = i :: (splitMonomOnY Y vs).1 := by
          rw [splitMonomOnY_eq_pair, splitMonomOnY_eq_pair]; dsimp only
          rw [List.filterMap_cons, hfi]
        have hl2 : (splitMonomOnY Y (v :: vs)).2 = (splitMonomOnY Y vs).2 := by
          rw [splitMonomOnY_eq_pair, splitMonomOnY_eq_pair]; dsimp only
          rw [List.filter_cons]; simp [hany]
        rw [hl1, hl2, List.length_cons, List.length_cons]
        refine ⟨by have := ih.1; omega, ?_⟩
        have hemb_c : embedRawMonom Y (i :: (splitMonomOnY Y vs).1) =
            [v] ++ embedRawMonom Y (splitMonomOnY Y vs).1 := by
          rw [embedRawMonom_cons, hget i hi, hvi]; rfl
        rw [hemb_c, hvc, rawToMonom_append, rawToMonom_append, add_assoc, ih.2]
      · have hfi := (hfindY v).2 hv
        have hany : (Y.any fun y ↦ y == v) = false := Bool.eq_false_iff.2 fun h ↦ by
          obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h; exact hv ((beq_iff_eq.1 he) ▸ hy)
        have hl1 : (splitMonomOnY Y (v :: vs)).1 = (splitMonomOnY Y vs).1 := by
          rw [splitMonomOnY_eq_pair, splitMonomOnY_eq_pair]; dsimp only
          rw [List.filterMap_cons, hfi]
        have hl2 : (splitMonomOnY Y (v :: vs)).2 = [v] ++ (splitMonomOnY Y vs).2 := by
          rw [splitMonomOnY_eq_pair, splitMonomOnY_eq_pair]; dsimp only
          rw [List.filter_cons]; simp [hany]
        rw [hl1, hl2, List.length_append, List.length_singleton, List.length_cons]
        exact ⟨by have := ih.1; omega, by
          rw [hvc, rawToMonom_append, rawToMonom_append, ← ih.2]; abel⟩
  have hrest_eq : rawToMonom Y.length (splitMonomOnY Y τ).1 =
      restrictMonom Y (rawToMonom n τ) := by
    obtain ⟨_, happ, _, hrmd, _⟩ := restrictMonom_spec hYs hYn
    have hadd_r : ∀ a b : Fin n →₀ ℕ,
        restrictMonom Y (a + b) = restrictMonom Y a + restrictMonom Y b :=
      fun a b ↦ Finsupp.ext fun i ↦ by rw [happ, Finsupp.add_apply, Finsupp.add_apply, happ, happ]
    have hout_r : restrictMonom Y (rawToMonom n (splitMonomOnY Y τ).2) = 0 :=
      Finsupp.ext fun i ↦ by
        rw [happ, rawToMonom_apply, Finsupp.zero_apply]
        exact List.count_eq_zero.2 fun hm ↦ (hout_mem _ hm).2 (List.getElem_mem i.2)
    rw [← hlen_m.2, hadd_r, ((embedRawPoly_spec hYs hYn).1 _ hloc_wf).2.2.2, hrmd, hout_r, add_zero]
  exact ⟨hloc_wf, hout_wf, hout_mem, hlen_m.1, hlen_m.2, hrest_eq⟩

/-- Exact soundness, degree bound, certificate validity, and full CPC-irreducibility of
`reduceTermAllCPC`. -/
theorem reduceTermAllCPC_spec {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (d : ℕ) (C : Instance Γ)
    (f : MvPolynomial (Fin C.numVars) ℚ)
    (hno_emp : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = false)
    (hn0 : C.numVars ≠ 0) (hm0 : D.card ≠ 0)
    (hne_b : netHasEmptyDom C.numVars D.card (pcNet D C) = false)
    (t : RawTerm) (htw : RawMonom.WF C.numVars t.1) (htnz : t.2 ≠ 0) (htd : t.1.length ≤ d)
    (htrep : ∀ u ∈ t.1, u ∈ repVarSet C.numVars D.card (pcNet D C))
    (htsyn : f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom C.numVars t.1) ≤
      _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) :
    RawPoly.WF C.numVars
        (reduceTermAllCPC D d (buildCPCBlks C.numVars D.card (pcNet D C)) t).1 ∧
    (∀ s ∈ (reduceTermAllCPC D d (buildCPCBlks C.numVars D.card (pcNet D C)) t).1,
      s.1.length ≤ t.1.length ∧
      (∀ u ∈ s.1, u ∈ repVarSet C.numVars D.card (pcNet D C)) ∧
      (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom C.numVars s.1) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) ∧
      (∀ xi ∈ cpcRawClasses C.numVars D.card (pcNet D C),
        ∀ gl ∈ cpcFGLMLookup D ((cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length,
            cpcIdxPts C.numVars D.card (pcNet D C) xi
              (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2),
          ¬ rawToMonom C.numVars
              (embedRawMonom (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2
                (gl.headD ([], 0)).1) ≤
            rawToMonom C.numVars s.1)) ∧
    RawCertValid (dualDiscGB Γ C) f
      (reduceTermAllCPC D d (buildCPCBlks C.numVars D.card (pcNet D C)) t).2 ∧
    monomial (rawToMonom C.numVars t.1) t.2 =
      rawToMvPoly C.numVars
          (reduceTermAllCPC D d (buildCPCBlks C.numVars D.card (pcNet D C)) t).1 +
        rawCertEval C.numVars
          (reduceTermAllCPC D d (buildCPCBlks C.numVars D.card (pcNet D C)) t).2 := by
  classical
  let n := C.numVars; let m := D.card; set dl := domList D; set G := dualDiscGB Γ C
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  set cpcCls := cpcRawClasses n m net
  set cpcBlks := buildCPCBlks n m net
  set repVars := repVarSet n m net
  obtain ⟨_, hraw_mem⟩ := buildRawAllGB_wf_and_eq hΓ C hno_emp hn0 hm0 hne_b
  obtain ⟨_, hpc, hdom_eq, _, _⟩ := (stabilizePC_exact hΓ C (Or.inr hno_emp)).2.2 hne_b
  have hdom_ne : ∀ p : Fin n, (netDom n net p).Nonempty := fun p ↦ (hdom_eq p).1
  obtain ⟨hcpc_wf, _, hcpc_disj, _⟩ := buildPermClasses_spec 3 0 hpc hdom_ne
  have hcpcBlks_disj : cpcBlks.Pairwise (fun b₁ b₂ ↦ ∀ u ∈ b₁.1, u ∉ b₂.1) := by
    dsimp only [cpcBlks]; rw [buildCPCBlks_eq_map]
    have hsubY : ∀ xi ∈ cpcCls, ∀ y ∈ (cpcColumnSplit n m net xi).2, y ∈ xi :=
      fun xi hxi y hy ↦ ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.1 y hy).1
    have haux : ∀ ls : List (List ℕ), (∀ xi ∈ ls, xi ∈ cpcCls) →
        ls.Pairwise (fun c₁ c₂ ↦ ∀ u ∈ c₁, u ∉ c₂) →
        (ls.map fun xi ↦
          let Y := (cpcColumnSplit n m net xi).2
          (Y, cpcIdxPts n m net xi Y)).Pairwise (fun b₁ b₂ ↦ ∀ u ∈ b₁.1, u ∉ b₂.1) := by
      intro ls; induction ls with
      | nil => intro _ _; exact .nil
      | cons x xs ih =>
        intro hls hpw; obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 hpw
        refine List.pairwise_cons.2 ⟨fun b hb u hu1 hu2 ↦ ?_,
          ih (fun y hy ↦ hls y (List.mem_cons_of_mem _ hy)) hxs⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        exact hx y hy u (hsubY x (hls x List.mem_cons_self) u hu1)
          (hsubY y (hls y (List.mem_cons_of_mem _ hy)) u hu2)
    exact haux cpcCls (fun _ h ↦ h) hcpc_disj
  set flt := cpcBlks.filter fun blk ↦ t.1.any fun v ↦ blk.1.any fun y ↦ y == v
  have hflt_le : flt.length ≤ d := by
    have hcard : ∀ ls : List (List ℕ × List (List ℕ)),
        ls.Pairwise (fun b₁ b₂ ↦ ∀ u ∈ b₁.1, u ∉ b₂.1) →
        ∀ S : Finset ℕ, (∀ b ∈ ls, ∃ v ∈ S, v ∈ b.1) → ls.length ≤ S.card := by
      intro ls; induction ls with
      | nil => simp
      | cons b bs ih =>
        intro hp S hS; obtain ⟨hdb, hbs⟩ := List.pairwise_cons.1 hp
        obtain ⟨v, hvS, hvb⟩ := hS b List.mem_cons_self
        have hle := ih hbs (S.erase v) fun b' hb' ↦ by
          obtain ⟨w, hwS, hwb'⟩ := hS b' (List.mem_cons_of_mem _ hb')
          exact ⟨w, Finset.mem_erase.2 ⟨fun he ↦ hdb b' hb' v hvb (he ▸ hwb'), hwS⟩, hwb'⟩
        have hc := Finset.card_erase_of_mem hvS
        have hpos_S : 1 ≤ S.card := Finset.card_pos.2 ⟨v, hvS⟩
        simp only [List.length_cons]; omega
    refine (hcard flt (hcpcBlks_disj.filter _) t.1.toFinset fun blk hblk ↦ ?_).trans
      ((List.toFinset_card_le t.1).trans htd)
    obtain ⟨v, hv, hy⟩ := List.any_eq_true.1 (List.mem_filter.1 hblk).2
    obtain ⟨y, hyb, he⟩ := List.any_eq_true.1 hy
    exact ⟨v, List.mem_toFinset.2 hv, (beq_iff_eq.1 he) ▸ hyb⟩
  rw [reduceTermAllCPC_eq_foldl]
  rw [show cpcBlks.filter (fun blk ↦ t.1.any fun v ↦ blk.1.any fun y ↦ y == v) = flt from rfl,
    List.take_of_length_le hflt_le]
  have hidx_facts : ∀ xi ∈ cpcCls,
      let Y := (cpcColumnSplit n m net xi).2
      let idxPts := cpcIdxPts n m net xi Y
      idxPts ≠ [] ∧ idxPts.length ≤ m ∧
      (∀ row ∈ idxPts, row.length = Y.length ∧ ∀ a ∈ row, a < m) ∧
      (∀ gl ∈ cpcFGLMLookup D (Y.length, idxPts),
        RawPoly.WF Y.length gl ∧
        ∃ ql tl, gl = (ql, 1) :: tl ∧ 1 ≤ ql.length) := by
    intro xi hxi
    have hsp := cpcClassRawGB_spec hΓ C hne_b hxi
    have hp0_in := (hcpc_wf xi hxi).2.2 (xi.headD 0) (by
      cases hx : xi with | nil => exact absurd hx (hcpc_wf xi hxi).1 | cons _ _ => simp)
    set Y := (cpcColumnSplit n m net xi).2
    set idxPts := cpcIdxPts n m net xi Y
    have hne_i : idxPts ≠ [] := fun h0 ↦ by
      have hc := congrArg List.length h0
      dsimp only [idxPts] at hc
      rw [cpcIdxPts_eq_map, List.length_map, List.length_nil] at hc
      have hge3 : 3 ≤ (netDomIndices n m net (xi.headD 0)).length := hp0_in.2.1
      omega
    have hle_i : idxPts.length ≤ m := by
      dsimp only [idxPts]
      rw [cpcIdxPts_eq_map, netDomIndices_eq_filter, List.length_map]
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact (Finset.card_le_card fun a ha ↦ Finset.mem_range.2
        (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 ha)).1)).trans_eq
        (Finset.card_range m)
    have hrows : ∀ row ∈ idxPts, row.length = Y.length ∧ ∀ a ∈ row, a < m := fun row hr ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
      obtain ⟨ham, hda⟩ := (mem_netDomIndices_iff (D := D) ⟨xi.headD 0, hp0_in.1⟩ a).1 ha
      exact ⟨List.length_map _, fun b hb ↦ by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        exact (netPermPartner_spec hpc ⟨_, hp0_in.1⟩ ⟨y, (hsp.2.2.1 y hy).2⟩ ham hda).1⟩
    have hpts_ne : (idxPts.map fun row ↦ row.map fun a ↦ dl.getD a 0) ≠ [] :=
      fun h ↦ hne_i (by simpa using h)
    have hfg := (fglmRun_spec Y.length hpts_ne).2.1
    refine ⟨hne_i, hle_i, hrows, fun gl hgl ↦ ?_⟩
    rw [hsp.2.2.2.2.2.2.1] at hgl
    obtain ⟨hgw, ql, tl, hge, hqpos, _, _, _⟩ := hfg gl hgl
    exact ⟨hgw, ql, tl, hge, hqpos⟩
  have honeBlk : ∀ blk ∈ flt, ∀ s : RawTerm, RawMonom.WF n s.1 → s.2 ≠ 0 →
      s.1.length ≤ t.1.length → (∀ u ∈ s.1, u ∈ repVars) →
      (∀ b ∈ cpcBlks, b ∉ flt → ∀ u ∈ s.1, u ∉ b.1) →
      (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n s.1) ≤
        _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) →
      let r1 := reduceTermOneCPC D d blk s
      RawPoly.WF n r1.1 ∧
      (∀ w ∈ r1.1, w.1.length ≤ t.1.length ∧ (∀ u ∈ w.1, u ∈ repVars) ∧
        (∀ b ∈ cpcBlks, b ∉ flt → ∀ u ∈ w.1, u ∉ b.1) ∧
        (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n w.1) ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) ∧
        (∀ b ∈ cpcBlks, b ≠ blk → restrictMonom b.1 (rawToMonom n w.1) =
          restrictMonom b.1 (rawToMonom n s.1)) ∧
        (∀ gl ∈ cpcFGLMLookup D (blk.1.length, blk.2),
          ¬ rawToMonom n (embedRawMonom blk.1 (gl.headD ([], 0)).1) ≤ rawToMonom n w.1)) ∧
      RawCertValid G f r1.2 ∧
      monomial (rawToMonom n s.1) s.2 = rawToMvPoly n r1.1 + rawCertEval n r1.2 := by
    intro blk hblk_f s hsw hsnz hsl hsrep hsdisj hssyn
    have hblk_m : blk ∈ cpcBlks := (List.mem_filter.1 hblk_f).1
    obtain ⟨xi, hxi, hblk_eq⟩ := List.mem_map.1 hblk_m
    set Y := (cpcColumnSplit n m net xi).2
    set idxPts := cpcIdxPts n m net xi Y
    have hsp_cpc := cpcClassRawGB_spec hΓ C hne_b hxi
    have hYs : Y.Pairwise (· < ·) := hsp_cpc.2.1
    have hYn : ∀ y ∈ Y, y < n := fun y hy ↦ (hsp_cpc.2.2.1 y hy).2
    have hYlen : Y.length ≤ m.factorial := hsp_cpc.2.2.2.1
    have hlk : cpcFGLMLookup D (Y.length, idxPts) =
        (fglmRun Y.length (idxPts.map fun row ↦ row.map fun a ↦ dl.getD a 0)).1 :=
      hsp_cpc.2.2.2.2.2.2.1
    have hYrep : ∀ y ∈ Y, y ∈ repVars := fun y hy ↦
      ⟨Y, List.mem_append_right _ (List.mem_map.2 ⟨blk, hblk_m, by rw [← hblk_eq]⟩), hy⟩
    obtain ⟨hlocw, houtw, houtm, hsp_l, hsp_m, hsp_rest⟩ := splitMonomOnY_spec hYs hYn hsw
    set loc := (splitMonomOnY Y s.1).1; set out := (splitMonomOnY Y s.1).2
    obtain ⟨hemb_m, hemb_lt, hemb_p⟩ := embedRawPoly_spec hYs hYn
    have hdisj_b : ∀ b ∈ cpcBlks, b ≠ blk → ∀ y ∈ Y, y ∉ b.1 := fun b hb hne y hy hyb ↦ by
      obtain ⟨i1, hi1, he1⟩ := List.getElem_of_mem hblk_m
      obtain ⟨i2, hi2, he2⟩ := List.getElem_of_mem hb
      have hij : i1 ≠ i2 := fun h ↦ by subst h; exact hne (he2.symm.trans he1)
      have hy1 : y ∈ cpcBlks[i1].1 := by rw [he1, ← hblk_eq]; exact hy
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.1 hcpcBlks_disj i1 i2 hi1 hi2 hlt y hy1 (he2.symm ▸ hyb)
      · exact List.pairwise_iff_getElem.1 hcpcBlks_disj i2 i1 hi2 hi1 hgt y (he2.symm ▸ hyb) hy1
    obtain ⟨hidx_ne, hidx_le, hidx_rows, hgl_info⟩ := hidx_facts xi hxi
    rw [reduceTermOneCPC_eq_ite]; dsimp only
    rw [← hblk_eq]; dsimp only
    cases hlemp : loc.isEmpty
    · rw [(cpcLocalDivLookup_spec D d).2.1 Y.length idxPts loc hYlen hidx_le hidx_rows hlocw
        (by omega)]
      obtain ⟨hremw, hremt, hsteps, hdiv_mv⟩ := cpcLocalDiv_spec D hidx_ne hidx_rows hlocw
      set remL := (cpcLocalDiv D ((Y.length, idxPts), loc)).1
      set stepsL := (cpcLocalDiv D ((Y.length, idxPts), loc)).2
      obtain ⟨herw, herm⟩ := hemb_p remL hremw
      obtain ⟨hrpw, hrpm⟩ := rawPolyMonomMul_spec s.2 houtw herw
      have hemb_syn : ∀ {a b : RawMonom}, RawMonom.WF Y.length a → RawMonom.WF Y.length b →
          _root_.MonomialOrder.degLex.toSyn (rawToMonom Y.length a) ≤
            _root_.MonomialOrder.degLex.toSyn (rawToMonom Y.length b) →
          _root_.MonomialOrder.degLex.toSyn (rawToMonom n (embedRawMonom Y a)) ≤
            _root_.MonomialOrder.degLex.toSyn (rawToMonom n (embedRawMonom Y b)) := by
        intro a b ha hb h
        rcases rawMonomLt_trichotomy a b with h1 | rfl | h2
        · exact ((rawMonomLt_iff_degLex_lt (hemb_m a ha).1 (hemb_m b hb).1).1
            ((hemb_lt a b ha hb).symm ▸ h1)).le
        · exact le_rfl
        · exact absurd ((rawMonomLt_iff_degLex_lt hb ha).1 h2) (not_lt_of_ge h)
      refine ⟨hrpw, fun w hw ↦ ?_, fun e he ↦ ?_, ?_⟩
      · rw [rawPolyMonomMul_of_ne hsnz] at hw
        obtain ⟨eu, heu, rfl⟩ := List.mem_map.1 hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 heu
        have huw := (hremw.1 u hu).1
        obtain ⟨hul, hunlt, hundiv⟩ := hremt u hu
        obtain ⟨heuw, heul, heuY, heud⟩ := hemb_m u.1 huw
        obtain ⟨_, hml, hmm⟩ := rawMonomMul_spec houtw heuw
        have husyn := hemb_syn huw hlocw (by
          rcases rawMonomLt_trichotomy u.1 loc with h1 | he | h2
          · exact ((rawMonomLt_iff_degLex_lt huw hlocw).1 h1).le
          · rw [he]
          · exact absurd h2 hunlt)
        have hw_vars : ∀ v ∈ rawMonomMul out (embedRawMonom Y u.1), v ∈ out ∨ v ∈ Y :=
          fun v hv ↦ (mem_rawMonomMul_or houtw heuw hv).imp id fun h ↦ heuY v h
        have hrest_Y : restrictMonom Y (rawToMonom n (rawMonomMul out (embedRawMonom Y u.1))) =
            rawToMonom Y.length u.1 := by
          obtain ⟨_, happ, _, hrmd, _⟩ := restrictMonom_spec hYs hYn
          have hadd_r : ∀ a b : Fin n →₀ ℕ,
              restrictMonom Y (a + b) = restrictMonom Y a + restrictMonom Y b :=
            fun a b ↦ Finsupp.ext fun i ↦ by
              rw [happ, Finsupp.add_apply, Finsupp.add_apply, happ, happ]
          have hout_r : restrictMonom Y (rawToMonom n out) = 0 :=
            Finsupp.ext fun i ↦ by
              rw [happ, rawToMonom_apply, Finsupp.zero_apply]
              exact List.count_eq_zero.2 fun hm ↦ (houtm _ hm).2 (List.getElem_mem i.2)
          rw [hmm, hadd_r, heud, hrmd, hout_r, zero_add]
        dsimp only
        refine ⟨by rw [hml, heul]; omega,
          fun v hv ↦ (hw_vars v hv).elim (fun h ↦ hsrep v (houtm v h).1) fun h ↦ hYrep v h,
          fun b hb hbf v hv ↦ (hw_vars v hv).elim (fun h ↦ hsdisj b hb hbf v (houtm v h).1)
            fun h ↦ hdisj_b b hb (fun he ↦ hbf (he ▸ hblk_f)) v h,
          fun hfnz ↦ by
            rw [hmm, add_comm]
            exact (degLex_add_le_add_right (rawToMonom n out) husyn).trans
              (by rw [hsp_m]; exact hssyn hfnz),
          fun b hb hne ↦ ?_,
          fun gl hgl hdiv ↦ ?_⟩
        · obtain ⟨xib, hxib, hbe⟩ := List.mem_map.1 hb
          have hspb := cpcClassRawGB_spec hΓ C hne_b hxib
          have hYb_s : b.1.Pairwise (· < ·) := by rw [← hbe]; exact hspb.2.1
          have hYb_n : ∀ y ∈ b.1, y < n := by rw [← hbe]; exact fun y hy ↦ (hspb.2.2.1 y hy).2
          have happb := (restrictMonom_spec hYb_s hYb_n).2.1
          have hemb0 : ∀ μ : RawMonom, RawMonom.WF Y.length μ → ∀ j : Fin b.1.length,
              rawToMonom n (embedRawMonom Y μ) ⟨b.1[j.1], hYb_n _ (List.getElem_mem j.2)⟩ = 0 :=
            fun μ hμ j ↦ by
              rw [(hemb_m μ hμ).2.2.2, Finsupp.mapDomain_of_notMem_range]
              rintro ⟨i, he⟩
              have hval : Y[i.1] = b.1[j.1] := congrArg Fin.val he
              exact hdisj_b b hb (hblk_eq ▸ hne) Y[i.1] (List.getElem_mem i.2)
                (hval.symm ▸ List.getElem_mem j.2)
          ext j; rw [happb, happb, hmm, ← hsp_m, Finsupp.add_apply, Finsupp.add_apply,
            hemb0 u.1 huw j, hemb0 loc hlocw j, add_zero, zero_add]
        · obtain ⟨hglw, ql, _, rfl, _⟩ := hgl_info gl hgl
          rw [hlk] at hgl
          dsimp only [List.headD_cons] at hdiv
          rw [(hemb_m ql (hglw.1 (ql, 1) List.mem_cons_self).1).2.2.2,
            (restrictMonom_spec hYs hYn).2.2.1, hrest_Y] at hdiv
          exact hundiv _ hgl hdiv
      · obtain ⟨st, hst, hopt⟩ := List.mem_filterMap.1 he
        obtain ⟨hνw, hqnz, hglm, _, hst_syn⟩ := hsteps st hst
        have hq2_nz : s.2 * st.1.2 ≠ 0 := mul_ne_zero hsnz hqnz
        have hglm' : st.2 ∈ cpcFGLMLookup D (Y.length, idxPts) := by rwa [hlk]
        obtain ⟨hglw, ql, tl, hgle, _⟩ := hgl_info st.2 hglm'
        have hqw : RawMonom.WF Y.length ql := ((hgle ▸ hglw).1 (ql, 1) List.mem_cons_self).1
        obtain ⟨heνw, _, _, heνd⟩ := hemb_m st.1.1 hνw
        obtain ⟨hcmw, _, hcmm⟩ := rawMonomMul_spec houtw heνw
        obtain ⟨hcofw, hcofm⟩ := rawPolyMonom_spec hcmw (s.2 * st.1.2)
        obtain ⟨hegw, _⟩ := hemb_p st.2 hglw
        have heg_all : embedRawPoly Y st.2 ∈ buildRawAllGB D n net :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
            ⟨xi, hxi, List.mem_append_left _ (List.mem_map_of_mem hglm')⟩))
        split_ifs at hopt
        injection hopt with hee; rw [← hee]
        have hcof_nz : rawToMvPoly n
            (rawPolyMonom (rawMonomMul out (embedRawMonom Y st.1.1)) (s.2 * st.1.2)) ≠ 0 := by
          rw [hcofm]; simp [hq2_nz]
        have heg_cons : embedRawPoly Y st.2 = (embedRawMonom Y ql, 1) :: embedRawPoly Y tl := by
          rw [hgle]; rfl
        obtain ⟨hegnz, hegd, _, _⟩ := rawToMvPoly_cons_leading (heg_cons ▸ hegw)
        refine ⟨hcofw, hegw, (hraw_mem _ heg_all).2, hcof_nz, heg_cons ▸ hegnz, fun hfnz ↦ ?_⟩
        rw [_root_.MonomialOrder.degLex.degree_mul hcof_nz (heg_cons ▸ hegnz), hcofm,
          _root_.MonomialOrder.degLex.degree_monomial, ite_eq_right hq2_nz, heg_cons, hegd, hcmm]
        have hadd_emb : rawToMonom n (embedRawMonom Y st.1.1) +
            rawToMonom n (embedRawMonom Y ql) =
            rawToMonom n (embedRawMonom Y (rawMonomMul st.1.1 ql)) := by
          rw [heνd, (hemb_m ql hqw).2.2.2, ← Finsupp.mapDomain_add,
            ← (rawMonomMul_spec hνw hqw).2.2, (hemb_m _ (rawMonomMul_spec hνw hqw).1).2.2.2]
        rw [add_assoc, hadd_emb, add_comm (rawToMonom n out)]
        have h1 := hemb_syn (rawMonomMul_spec hνw hqw).1 hlocw
          (by rw [(rawMonomMul_spec hνw hqw).2.2]; simpa [hgle] using hst_syn)
        exact (degLex_add_le_add_right (rawToMonom n out) h1).trans
          (by rw [hsp_m]; exact hssyn hfnz)
      · have hren := congrArg
          (rename fun i : Fin Y.length ↦ (⟨Y[i.1], hYn _ (List.getElem_mem i.2)⟩ : Fin n)) hdiv_mv
        rw [rename_monomial, ← (hemb_m loc hlocw).2.2.2, map_add, ← herm, map_list_sum] at hren
        have hmul_out : monomial (rawToMonom n s.1) s.2 =
            monomial (rawToMonom n out) s.2 * monomial (rawToMonom n (embedRawMonom Y loc)) 1 := by
          rw [monomial_mul_monomial, mul_one, add_comm, hsp_m]
        rw [hmul_out, hren, mul_add, ← hrpm, mul_list_sum]
        congr 1; dsimp only [rawCertEval]
        have hsum_eq : ∀ ls : List ((RawMonom × ℚ) × RawPoly), (∀ st ∈ ls, st ∈ stepsL) →
            (ls.map fun st ↦ monomial (rawToMonom n out) s.2 *
              rename (fun i : Fin Y.length ↦ (⟨Y[i.1], hYn _ (List.getElem_mem i.2)⟩ : Fin n))
                (monomial (rawToMonom Y.length st.1.1) st.1.2 * rawToMvPoly Y.length st.2)).sum =
            ((ls.filterMap fun st ↦
              let cof := rawPolyMonom (rawMonomMul out (embedRawMonom Y st.1.1)) (s.2 * st.1.2)
              if cof.isEmpty then none else some (cof, embedRawPoly Y st.2)).map
                fun e ↦ rawToMvPoly n e.1 * rawToMvPoly n e.2).sum := by
          intro ls; induction ls with
          | nil => simp
          | cons st ss ih =>
            intro hls
            obtain ⟨hνw, hqnz, hglm, _, _⟩ := hsteps st (hls st List.mem_cons_self)
            have hq2 : s.2 * st.1.2 ≠ 0 := mul_ne_zero hsnz hqnz
            obtain ⟨heνw, _, _, heνd⟩ := hemb_m st.1.1 hνw
            obtain ⟨hcmw, _, hcmm⟩ := rawMonomMul_spec houtw heνw
            have hglm' : st.2 ∈ cpcFGLMLookup D (Y.length, idxPts) := by rwa [hlk]
            have hglw := (hgl_info st.2 hglm').1
            have hne_cof : (rawPolyMonom (rawMonomMul out (embedRawMonom Y st.1.1))
                (s.2 * st.1.2)).isEmpty = false := by simp [rawPolyMonom_of_ne _ hq2]
            simp only [List.map_cons, List.sum_cons, List.filterMap_cons, hne_cof,
              Bool.false_eq_true, ↓reduceIte, ih fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)]
            congr 1
            rw [map_mul, rename_monomial, ← heνd, ← (hemb_p st.2 hglw).2,
              (rawPolyMonom_spec hcmw (s.2 * st.1.2)).2, ← mul_assoc, monomial_mul_monomial, hcmm]
        simpa [List.map_map, Function.comp_def] using hsum_eq stepsL fun _ h ↦ h
    · have hloc0 : loc = [] := List.isEmpty_iff.1 hlemp
      refine ⟨⟨fun w hw ↦ by rw [List.mem_singleton.1 hw]; exact ⟨hsw, hsnz⟩,
          List.pairwise_singleton _ _⟩, fun w hw ↦ ?_,
        by simp [RawCertValid], by simp [rawToMvPoly_singleton, rawCertEval]⟩
      rw [List.mem_singleton.1 hw]
      refine ⟨hsl, hsrep, hsdisj, hssyn, fun _ _ _ ↦ rfl, fun gl hgl hdiv ↦ ?_⟩
      obtain ⟨hglw, ql, _, rfl, hqpos⟩ := hgl_info gl hgl
      dsimp only [List.headD_cons] at hdiv
      rw [(hemb_m ql (hglw.1 (ql, 1) List.mem_cons_self).1).2.2.2,
        (restrictMonom_spec hYs hYn).2.2.1, ← hsp_rest, hloc0] at hdiv
      cases hq : ql with
      | nil => simp [hq] at hqpos
      | cons i _ =>
        have hi : i < Y.length :=
          (hglw.1 (ql, 1) List.mem_cons_self).1.2 i (hq ▸ List.mem_cons_self)
        have hle_i := hdiv ⟨i, hi⟩
        simp [rawToMonom_apply, hq] at hle_i
  have hflt_nd : flt.Nodup := by
    have hne_blk : ∀ b ∈ flt, b.1 ≠ [] := fun b hb ↦ by
      obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hb).1
      exact (cpcClassRawGB_spec hΓ C hne_b hxi).1
    have haux : ∀ ls : List (List ℕ × List (List ℕ)),
        (∀ b ∈ ls, b.1 ≠ []) → ls.Pairwise (fun b₁ b₂ ↦ ∀ u ∈ b₁.1, u ∉ b₂.1) → ls.Nodup := by
      intro ls; induction ls with
      | nil => intro _ _; exact .nil
      | cons b bs ih =>
        intro hne hp; obtain ⟨hdb, hbs⟩ := List.pairwise_cons.1 hp
        refine List.nodup_cons.2 ⟨fun hm ↦ ?_,
          ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) hbs⟩
        cases hb1 : b.1 with
        | nil => exact hne b List.mem_cons_self hb1
        | cons y _ => exact hdb b hm y (hb1 ▸ List.mem_cons_self) (hb1 ▸ List.mem_cons_self)
    exact haux flt hne_blk (hcpcBlks_disj.filter _)
  have hinvC : ∀ pref, pref <+: flt →
      let st := pref.foldl (fun (st : RawPoly × RawCert) blk ↦
        let mp := st.1.map (reduceTermOneCPC D d blk)
        ((mp.map Prod.fst).foldl rawPolyAdd [], st.2 ++ (mp.map Prod.snd).flatten)) ([t], [])
      RawPoly.WF n st.1 ∧
      (∀ s ∈ st.1, s.1.length ≤ t.1.length ∧ (∀ u ∈ s.1, u ∈ repVars) ∧
        (∀ b ∈ cpcBlks, b ∉ flt → ∀ u ∈ s.1, u ∉ b.1) ∧
        (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n s.1) ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) ∧
        (∀ b ∈ pref, ∀ gl ∈ cpcFGLMLookup D (b.1.length, b.2),
          ¬ rawToMonom n (embedRawMonom b.1 (gl.headD ([], 0)).1) ≤ rawToMonom n s.1)) ∧
      RawCertValid G f st.2 ∧
      monomial (rawToMonom n t.1) t.2 = rawToMvPoly n st.1 + rawCertEval n st.2 := by
    intro pref hp; induction pref using List.reverseRecOn with
    | nil =>
      refine ⟨⟨fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨htw, htnz⟩,
          List.pairwise_singleton _ _⟩, fun s hs ↦ ?_,
        by simp [RawCertValid], by simp [rawToMvPoly_singleton, rawCertEval]⟩
      rw [List.mem_singleton.1 hs]
      refine ⟨le_rfl, htrep, fun b hb hbf u hut hub ↦ hbf ?_, htsyn, by simp⟩
      exact List.mem_filter.2
        ⟨hb, List.any_eq_true.2 ⟨u, hut, List.any_eq_true.2 ⟨u, hub, by simp⟩⟩⟩
    | append_singleton ps blk ih =>
      obtain ⟨rest, hf⟩ := hp
      obtain ⟨hpw, hpb, hcv, hfe⟩ := ih ⟨blk :: rest, by simpa using hf⟩
      have hblk_f : blk ∈ flt := by rw [← hf]; simp
      have hblk_not_ps : blk ∉ ps := fun hm ↦
        (List.nodup_append.1 (hflt_nd.sublist (List.IsPrefix.sublist ⟨rest, hf⟩))).2.2
          blk hm blk (by simp) rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (ps.foldl (fun (st : RawPoly × RawCert) b ↦
        let mp := st.1.map (reduceTermOneCPC D d b)
        ((mp.map Prod.fst).foldl rawPolyAdd [], st.2 ++ (mp.map Prod.snd).flatten)) ([t], [])).1
      set prevC := (ps.foldl (fun (st : RawPoly × RawCert) b ↦
        let mp := st.1.map (reduceTermOneCPC D d b)
        ((mp.map Prod.fst).foldl rawPolyAdd [], st.2 ++ (mp.map Prod.snd).flatten)) ([t], [])).2
      set mp := prev.map (reduceTermOneCPC D d blk)
      let Pgood : RawMonom → Prop := fun m0 ↦
        m0.length ≤ t.1.length ∧ (∀ u ∈ m0, u ∈ repVars) ∧
        (∀ b ∈ cpcBlks, b ∉ flt → ∀ u ∈ m0, u ∉ b.1) ∧
        (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n m0) ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) ∧
        (∀ b ∈ ps ++ [blk], ∀ gl ∈ cpcFGLMLookup D (b.1.length, b.2),
          ¬ rawToMonom n (embedRawMonom b.1 (gl.headD ([], 0)).1) ≤ rawToMonom n m0)
      have hmp_s : ∀ p0 ∈ mp.map Prod.fst, RawPoly.WF n p0 ∧ ∀ w ∈ p0, Pgood w.1 := by
        intro p0 hp0
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp0
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hpr
        obtain ⟨hsw, hsnz⟩ := hpw.1 s hs
        obtain ⟨hsl, hsr, hsd, hss, hsps⟩ := hpb s hs
        obtain ⟨hw, hwt, _, _⟩ := honeBlk blk hblk_f s hsw hsnz hsl hsr hsd hss
        refine ⟨hw, fun w hwm ↦ ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hwt w hwm
        refine ⟨h1, h2, h3, h4, fun b hb gl hgl hdiv ↦ ?_⟩
        rcases List.mem_append.1 hb with hbp | hbb
        · have hb_f : b ∈ flt := hf ▸ List.mem_append_left _ (List.mem_append_left _ hbp)
          have hb_c : b ∈ cpcBlks := (List.mem_filter.1 hb_f).1
          have hne : b ≠ blk := fun he ↦ hblk_not_ps (he ▸ hbp)
          obtain ⟨xib, hxib, hbe⟩ := List.mem_map.1 hb_c
          have hspb := cpcClassRawGB_spec hΓ C hne_b hxib
          have hYs : b.1.Pairwise (· < ·) := by rw [← hbe]; exact hspb.2.1
          have hYn : ∀ y ∈ b.1, y < n := by rw [← hbe]; exact fun y hy ↦ (hspb.2.2.1 y hy).2
          have hglw : RawMonom.WF b.1.length (gl.headD ([], 0)).1 := by
            rw [← hbe] at hgl ⊢
            obtain ⟨hgw, ql, _, rfl, _⟩ := (hidx_facts xib hxib).2.2.2 gl hgl
            exact (hgw.1 (ql, 1) List.mem_cons_self).1
          rw [((embedRawPoly_spec hYs hYn).1 _ hglw).2.2.2,
            (restrictMonom_spec hYs hYn).2.2.1, h5 b hb_c hne,
            ← (restrictMonom_spec hYs hYn).2.2.1,
            ← ((embedRawPoly_spec hYs hYn).1 _ hglw).2.2.2] at hdiv
          exact hsps b hbp gl hgl hdiv
        · rw [List.mem_singleton.1 hbb] at hgl hdiv; exact h6 gl hgl hdiv
      obtain ⟨hnw, hnb, hnm⟩ := foldl_rawPolyAdd_spec [] (mp.map Prod.fst) Pgood
        ⟨by simp, .nil⟩ (by simp) hmp_s
      refine ⟨hnw, hnb, fun e he ↦ ?_, ?_⟩
      · rcases List.mem_append.1 he with h1 | h2
        · exact hcv e h1
        · obtain ⟨c, hcm, hes⟩ := List.mem_flatten.1 h2
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hcm
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hpr
          obtain ⟨hsw, hsnz⟩ := hpw.1 s hs
          obtain ⟨hsl, hsr, hsd, hss, _⟩ := hpb s hs
          exact (honeBlk blk hblk_f s hsw hsnz hsl hsr hsd hss).2.2.1 e hes
      · have hce_app : rawCertEval n (prevC ++ (mp.map Prod.snd).flatten) =
            rawCertEval n prevC + ((mp.map Prod.snd).map (rawCertEval n)).sum := by
          rw [← rawCertEval_flatten]; dsimp only [rawCertEval]
          rw [List.map_append, List.sum_append]
        dsimp only; rw [hfe, hnm, hce_app]
        have hprev_eq : rawToMvPoly n prev =
            ((mp.map Prod.fst).map (rawToMvPoly n)).sum +
            ((mp.map Prod.snd).map (rawCertEval n)).sum := by
          dsimp only [mp]
          rw [rawToMvPoly_eq_sum_map n prev, List.map_map, List.map_map, List.map_map,
            List.map_map, list_sum_map_add]
          dsimp only [Function.comp_def]
          refine congrArg List.sum (List.map_congr_left fun s hs ↦ ?_)
          obtain ⟨hsw, hsnz⟩ := hpw.1 s hs
          obtain ⟨hsl, hsr, hsd, hss, _⟩ := hpb s hs
          exact (honeBlk blk hblk_f s hsw hsnz hsl hsr hsd hss).2.2.2
        rw [rawToMvPoly_nil, zero_add]; linear_combination hprev_eq
  obtain ⟨hw, hb, hcv, hfe⟩ := hinvC flt (List.prefix_refl flt)
  refine ⟨hw, fun s hs ↦ ?_, hcv, hfe⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb s hs
  refine ⟨h1, h2, h4, fun xi hxi gl hgl hdiv ↦ ?_⟩
  set blk := ((cpcColumnSplit n m net xi).2, cpcIdxPts n m net xi (cpcColumnSplit n m net xi).2)
  have hbm : blk ∈ cpcBlks := List.mem_map_of_mem hxi
  by_cases hbf : blk ∈ flt
  · exact h5 blk hbf gl hgl hdiv
  · obtain ⟨hglw, ql, _, rfl, hqpos⟩ := (hidx_facts xi hxi).2.2.2 gl hgl
    cases hq : ql with
    | nil => simp [hq] at hqpos
    | cons i is =>
      have hi : i < blk.1.length :=
        (hglw.1 (ql, 1) List.mem_cons_self).1.2 i (hq ▸ List.mem_cons_self)
      have hyn : blk.1[i] < n :=
        ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.1 _ (List.getElem_mem hi)).2
      have hpos : 1 ≤ (s.1).count blk.1[i] := by
        rw [← rawToMonom_apply n s.1 ⟨blk.1[i], hyn⟩]
        refine le_trans ?_ (hdiv ⟨blk.1[i], hyn⟩)
        dsimp only [List.headD_cons]
        rw [hq, embedRawMonom_cons, rawToMonom_apply, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some, List.count_cons_self]
        omega
      exact h3 blk hbm hbf blk.1[i] (List.count_pos_iff.1 hpos) (List.getElem_mem hi)

end CertSpecHelpers

end Papers.arxiv_2410_22102
