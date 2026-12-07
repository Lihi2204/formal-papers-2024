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

public import Papers.arxiv_2410_22102.DualDiscriminatorDFL

/-!
# Dual Discriminator: Local CPC Division, Two-Stage Certificate Finder, and L1/Denominator Bounds

This module defines the constant-time bounded lookup table `cpcLocalDivLookup` for local CPC
`degLex` division, the two-stage ideal membership certificate finder `dualDiscProveRaw` /
`dualDiscProveMembership` for `IMP_d(Γ)` (Corollary 1.4), and the common-denominator and rational
`L¹` bit-complexity invariants (`RawPolyBounded`, `polytime_sumBoundedPolys`) controlling all
intermediate polynomials during reduction.

## Main definitions

* `Papers.arxiv_2410_22102.cpcLocalDiv` / `Papers.arxiv_2410_22102.cpcLocalDivLookup`:
  single-pass local `degLex` monomial division modulo an FGLM basis and its bounded lookup table.
* `Papers.arxiv_2410_22102.dualDiscProveRaw` /
  `Papers.arxiv_2410_22102.dualDiscProveMembership`: two-stage membership proof algorithm for
  `IMP_d(Γ)`.
* `Papers.arxiv_2410_22102.RawPolyBounded`: common-denominator and `L¹`-norm invariant.

## Main results

* `Papers.arxiv_2410_22102.cpcLocalDiv_spec` /
  `Papers.arxiv_2410_22102.cpcLocalDivLookup_spec`: soundness, polynomial-time computability,
  and uniform constant bounds of local CPC division.
* `Papers.arxiv_2410_22102.polytime_sumBoundedPolys`: polynomial-time summation of lists of
  `RawPolyBounded` polynomials.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open Cslib.Complexity Turing.MultiTapeTM
open scoped _root_.MonomialOrder

/-! ### Local CPC division & constant-time bounded lookup table -/

section LocalDivision

private theorem degree_le_of_degLex_le {n : ℕ} {α β : Fin n →₀ ℕ}
    (h : _root_.MonomialOrder.degLex.toSyn α ≤ _root_.MonomialOrder.degLex.toSyn β) :
    α.degree ≤ β.degree := by
  by_contra hgt
  have hlt : β ≺[_root_.MonomialOrder.degLex] α := by
    rw [_root_.MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    exact Or.inl (lt_of_not_ge hgt)
  exact not_lt_of_ge h hlt

/-- Single-pass local `degLex` division of a monomial `μ_loc` modulo
`(fglmOnIdxPts D (r, idxPts)).1` in `ℚ[Fin r]`. -/
@[expose]
noncomputable def cpcLocalDiv (D : Finset ℚ) (inp : (ℕ × List (List ℕ)) × RawMonom) :
    RawPoly × List ((RawMonom × ℚ) × RawPoly) :=
  let r := inp.1.1
  let locG := (fglmOnIdxPts D inp.1).1
  let mons := (enumMonomsUpTo r inp.2.length).reverse
  mons.foldl
    (fun st τ ↦
      let c := rawPolyCoeff st.1 τ
      if c = 0 then st
      else
        match locG.find? (fun g ↦ (rawMonomDiv τ (g.headD ([], 0)).1).isSome) with
        | none => st
        | some g =>
            let ν := (rawMonomDiv τ (g.headD ([], 0)).1).getD []
            (rawPolySub st.1 (rawPolyMonomMul c ν g), st.2 ++ [((ν, c), g)]))
    ([(inp.2, 1)], [])

/-- Unconditional well-formedness and degree preservation of `cpcLocalDiv` on any well-formed
monomial `μ` (even for arbitrary raw `idxPts`). -/
theorem cpcLocalDiv_wf_of_wf (D : Finset ℚ) {r : ℕ} (idxPts : List (List ℕ)) {μ : RawMonom}
    (hμ : RawMonom.WF r μ) :
    RawPoly.WF r (cpcLocalDiv D ((r, idxPts), μ)).1 ∧
      ∀ u ∈ (cpcLocalDiv D ((r, idxPts), μ)).1, u.1.length ≤ μ.length := by
  have hlocG_wf : ∀ g ∈ (fglmOnIdxPts D (r, idxPts)).1,
      RawPoly.WF r g ∧ ∀ u ∈ g, u.1.length ≤ (g.headD ([], 0)).1.length := by
    have hfstep : ∀ (pts : List (List ℚ))
      (st : List RawPoly × List (ℕ × List ℚ × RawMonom × RawPoly))
        (τ : RawMonom),
        RawMonom.WF r τ →
        (∀ g ∈ st.1, RawPoly.WF r g ∧ ∀ u ∈ g, u.1.length ≤ (g.headD ([], 0)).1.length) →
        (∀ row ∈ st.2, RawPoly.WF r row.2.2.2 ∧ ∀ u ∈ row.2.2.2, u.1.length ≤ τ.length) →
        (∀ g ∈ (fglmStep pts st τ).1, RawPoly.WF r g ∧
          ∀ u ∈ g, u.1.length ≤ (g.headD ([], 0)).1.length) ∧
        (∀ row ∈ (fglmStep pts st τ).2, RawPoly.WF r row.2.2.2 ∧
          ∀ u ∈ row.2.2.2, u.1.length ≤ τ.length) := by
      intro pts st τ hτw hg_ih hr_ih
      rw [fglmStep_eq_ite]; split_ifs
      · exact ⟨hg_ih, hr_ih⟩
      · have hred_w : ∀ (rows : List (ℕ × List ℚ × RawMonom × RawPoly)) (v : List ℚ) (p : RawPoly),
            (∀ row ∈ rows, RawPoly.WF r row.2.2.2 ∧ ∀ u ∈ row.2.2.2, u.1.length ≤ τ.length) →
            RawPoly.WF r p → (∀ u ∈ p, u.1.length ≤ τ.length) →
            let out := (fglmReduce rows v p).2
            RawPoly.WF r out ∧ ∀ u ∈ out, u.1.length ≤ τ.length := by
          intro rows; induction rows with
          | nil => intro _ p _ h1 h2; exact ⟨h1, h2⟩
          | cons row rs ihr =>
            intro v p hrr h1 h2
            obtain ⟨hrw, hrl'⟩ := hrr row List.mem_cons_self
            obtain ⟨hsw, _⟩ := rawPolySmul_spec (v.getD row.1 0) hrw
            obtain ⟨hdw, hdm⟩ := rawPolySub_spec h1 hsw
            refine ihr _ _ (fun x hx ↦ hrr x (List.mem_cons_of_mem _ hx)) hdw fun u hu ↦ ?_
            have huc := coeff_rawToMvPoly_of_wf hdw (rawToMonom r u.1)
            rw [monomToRaw_rawToMonom (hdw.1 u hu).1] at huc
            have hunz : (rawToMvPoly r
                (rawPolySub p (rawPolySmul (v.getD row.1 0) row.2.2.2))).coeff
                (rawToMonom r u.1) ≠ 0 := by
              cases hf : (rawPolySub p (rawPolySmul (v.getD row.1 0) row.2.2.2)).find?
                  (fun x ↦ decide (x.1 = u.1)) with
              | none => exact absurd (List.find?_eq_none.1 hf u hu) (by simp)
              | some x =>
                rw [hf] at huc; rw [huc]; exact (hdw.1 x (List.mem_of_find?_eq_some hf)).2
            rw [hdm] at hunz
            rcases Finset.mem_union.1 (support_sub _ _ _ (mem_support_iff.2 hunz)) with ha | hb
            · have hc1 := coeff_rawToMvPoly_of_wf h1 (rawToMonom r u.1)
              rw [monomToRaw_rawToMonom (hdw.1 u hu).1] at hc1
              cases hf : p.find? _ with
              | none => rw [hf] at hc1; exact absurd hc1 (mem_support_iff.1 ha)
              | some x =>
                have hxe : x.1 = u.1 := by simpa using List.find?_some hf
                exact hxe ▸ h2 x (List.mem_of_find?_eq_some hf)
            · have hc2 := coeff_rawToMvPoly_of_wf hsw (rawToMonom r u.1)
              rw [monomToRaw_rawToMonom (hdw.1 u hu).1] at hc2
              cases hf : List.find? _ _ with
              | none => rw [hf] at hc2; exact absurd hc2 (mem_support_iff.1 hb)
              | some x =>
                have hxm := List.mem_of_find?_eq_some hf
                have hxe : x.1 = u.1 := by simpa using List.find?_some hf
                rw [rawPolySmul_eq_ite] at hxm; split_ifs at hxm
                · cases hxm
                · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hxm
                  exact hxe ▸ hrl' w hw
        obtain ⟨hvp_w, hvp_l⟩ := hred_w st.2 _ [(τ, 1)] hr_ih
          ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨hτw, one_ne_zero⟩,
            List.pairwise_singleton _ _⟩
          (fun u hu ↦ by rw [List.mem_singleton.1 hu])
        dsimp only
        cases firstNonzeroRat _ with
        | none =>
          refine ⟨fun g hg ↦ ?_, hr_ih⟩
          rcases List.mem_append.1 hg with h1 | h2
          · exact hg_ih g h1
          · have hge := List.mem_singleton.1 h2
            refine ⟨hge ▸ hvp_w, fun u hu ↦ ?_⟩
            cases g with
            | nil => cases hu
            | cons hd tl =>
              have hpw := List.pairwise_cons.1 ((hge ▸ hvp_w).2)
              rcases List.mem_cons.1 hu with rfl | htl
              · exact le_rfl
              · exact length_le_of_rawMonomLt (hpw.1 u htl)
        | some piv =>
          refine ⟨hg_ih, fun row hr ↦ ?_⟩
          rcases List.mem_append.1 hr with h1 | h2
          · exact hr_ih row h1
          · rw [List.mem_singleton.1 h2]
            refine ⟨(rawPolySmul_spec _ hvp_w).1, fun u hu ↦ ?_⟩
            rw [rawPolySmul_eq_ite] at hu; split_ifs at hu
            · cases hu
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu; exact hvp_l w hw
    rw [fglmOnIdxPts_eq_fglmRun, fglmRun_eq_foldl]; dsimp only
    set pts := idxPts.map fun row ↦ row.map fun a ↦ (domList D).getD a 0
    obtain ⟨hm_mem, hm_pw, _⟩ := enumMonomsUpTo_spec r pts.length
    have hfold_g : ∀ pref, pref <+: enumMonomsUpTo r pts.length →
        let st := pref.foldl (fglmStep pts) ([], [])
        (∀ g ∈ st.1, RawPoly.WF r g ∧ ∀ u ∈ g, u.1.length ≤ (g.headD ([], 0)).1.length) ∧
        (∀ row ∈ st.2, RawPoly.WF r row.2.2.2 ∧
          ∀ u ∈ row.2.2.2, u.1.length ≤ (pref.getLastD []).length) := by
      intro pref hp; induction pref using List.reverseRecOn with
      | nil => exact ⟨by simp, by simp⟩
      | append_singleton ps τ ihp =>
        obtain ⟨rest, hf⟩ := hp
        obtain ⟨h1, h2⟩ := ihp ⟨τ :: rest, by simpa using hf⟩
        have hτw := ((hm_mem τ).1 (by rw [← hf]; simp)).1
        have hle_τ : (ps.getLastD []).length ≤ τ.length := by
          cases hps : ps using List.reverseRecOn with
          | nil => simp
          | append_singleton qs q =>
            rw [List.getLastD_concat]
            have hpw' := hm_pw.sublist (List.IsPrefix.sublist ⟨rest, hf⟩)
            rw [hps] at hpw'
            have := length_le_of_rawMonomLt
              ((List.pairwise_append.1 hpw').2.2 q (by simp) τ (by simp))
            omega
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.getLastD_concat]
        exact hfstep pts _ τ hτw h1 fun row hr ↦
          ⟨(h2 row hr).1, fun u hu ↦ ((h2 row hr).2 u hu).trans hle_τ⟩
    exact (hfold_g _ (List.prefix_refl _)).1
  dsimp only [cpcLocalDiv]
  obtain ⟨hm_mem, _⟩ := enumMonomsUpTo_spec r μ.length
  have hfold_d : ∀ (ls : List RawMonom), (∀ τ ∈ ls, RawMonom.WF r τ ∧ τ.length ≤ μ.length) →
      ∀ (st : RawPoly × List ((RawMonom × ℚ) × RawPoly)),
      RawPoly.WF r st.1 → (∀ u ∈ st.1, u.1.length ≤ μ.length) →
      let out := (ls.foldl (fun (st : RawPoly × List ((RawMonom × ℚ) × RawPoly)) τ ↦
        let c := rawPolyCoeff st.1 τ
        if c = 0 then st
        else match (fglmOnIdxPts D (r, idxPts)).1.find?
            (fun g ↦ (rawMonomDiv τ (g.headD ([], 0)).1).isSome) with
          | none => st
          | some g =>
              let ν := (rawMonomDiv τ (g.headD ([], 0)).1).getD []
              (rawPolySub st.1 (rawPolyMonomMul c ν g), st.2 ++ [((ν, c), g)])) st).1
      RawPoly.WF r out ∧ ∀ u ∈ out, u.1.length ≤ μ.length := by
    intro ls; induction ls with
    | nil => intro _ st h1 h2; exact ⟨h1, h2⟩
    | cons τ ts iht =>
      intro hls st h1 h2; dsimp only [List.foldl_cons]; split_ifs
      · exact iht (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)) st h1 h2
      · cases hf : List.find? _ _ with
        | none => exact iht (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)) st h1 h2
        | some g =>
          obtain ⟨hgw, hgl⟩ := hlocG_wf g (List.mem_of_find?_eq_some hf)
          obtain ⟨hτw, hτl⟩ := hls τ List.mem_cons_self
          have hfs := List.find?_some hf
          obtain ⟨ν, hνe⟩ := Option.isSome_iff_exists.1 hfs
          have hhd_w : RawMonom.WF r (g.headD ([], 0)).1 := by
            cases g with
            | nil => exact ⟨.nil, by simp⟩
            | cons hd _ => exact (hgw.1 hd List.mem_cons_self).1
          obtain ⟨hνw, _, hνl⟩ := (rawMonomDiv_spec hτw hhd_w).1 ν hνe
          simp only [hνe, Option.getD_some]
          obtain ⟨hmw, _⟩ := rawPolyMonomMul_spec (rawPolyCoeff st.1 τ) hνw hgw
          obtain ⟨hdw, hdm⟩ := rawPolySub_spec h1 hmw
          refine iht (fun x hx ↦ hls x (List.mem_cons_of_mem _ hx)) _ hdw fun u hu ↦ ?_
          have hc := coeff_rawToMvPoly_of_wf hdw (rawToMonom r u.1)
          rw [monomToRaw_rawToMonom (hdw.1 u hu).1] at hc
          have hunz : (rawToMvPoly r
              (rawPolySub st.1 (rawPolyMonomMul (rawPolyCoeff st.1 τ) ν g))).coeff
              (rawToMonom r u.1) ≠ 0 := by
            cases hfu : (rawPolySub st.1 (rawPolyMonomMul (rawPolyCoeff st.1 τ) ν g)).find?
                (fun x ↦ decide (x.1 = u.1)) with
            | none => exact absurd (List.find?_eq_none.1 hfu u hu) (by simp)
            | some x => rw [hfu] at hc; rw [hc]; exact (hdw.1 x (List.mem_of_find?_eq_some hfu)).2
          rw [hdm] at hunz
          rcases Finset.mem_union.1 (support_sub _ _ _ (mem_support_iff.2 hunz)) with ha | hb
          · have hc1 := coeff_rawToMvPoly_of_wf h1 (rawToMonom r u.1)
            rw [monomToRaw_rawToMonom (hdw.1 u hu).1] at hc1
            cases hfu : st.1.find? (fun x ↦ decide (x.1 = u.1)) with
            | none => rw [hfu] at hc1; exact absurd hc1 (mem_support_iff.1 ha)
            | some x =>
              have hxe : x.1 = u.1 := by simpa using List.find?_some hfu
              exact hxe ▸ h2 x (List.mem_of_find?_eq_some hfu)
          · have hc2 := coeff_rawToMvPoly_of_wf hmw (rawToMonom r u.1)
            rw [monomToRaw_rawToMonom (hdw.1 u hu).1] at hc2
            cases hfu : (rawPolyMonomMul (rawPolyCoeff st.1 τ) ν g).find?
                (fun x ↦ decide (x.1 = u.1)) with
            | none => rw [hfu] at hc2; exact absurd hc2 (mem_support_iff.1 hb)
            | some x =>
              have hxm := List.mem_of_find?_eq_some hfu
              have hxe : x.1 = u.1 := by simpa using List.find?_some hfu
              rw [rawPolyMonomMul_eq_ite] at hxm
              by_cases hc0 : rawPolyCoeff st.1 τ = 0
              · simp [hc0] at hxm
              · simp only [hc0, ↓reduceIte, List.mem_map] at hxm
                obtain ⟨w, hw, rfl⟩ := hxm
                have hml := (rawMonomMul_spec hνw (hgw.1 w hw).1).2.1
                have := hgl w hw; rw [← hxe, hml]; omega
  exact hfold_d _ (fun τ hτ ↦ (hm_mem τ).1 (List.mem_reverse.1 hτ)) _
    ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨hμ, one_ne_zero⟩,
      List.pairwise_singleton _ _⟩
    (fun u hu ↦ by rw [List.mem_singleton.1 hu])

/-- Exact soundness, irreducibility, and `degLex` bound of `cpcLocalDiv`. -/
theorem cpcLocalDiv_spec (D : Finset ℚ) {r : ℕ} {idxPts : List (List ℕ)} {μ : RawMonom}
    (hidx_ne : idxPts ≠ [])
    (_hidx_rows : ∀ row ∈ idxPts, row.length = r ∧ ∀ a ∈ row, a < D.card)
    (hμ : RawMonom.WF r μ) :
    RawPoly.WF r (cpcLocalDiv D ((r, idxPts), μ)).1 ∧
    (∀ t ∈ (cpcLocalDiv D ((r, idxPts), μ)).1, t.1.length ≤ μ.length ∧ ¬ rawMonomLt μ t.1 = true ∧
      ∀ g ∈ (fglmOnIdxPts D (r, idxPts)).1, ¬ rawToMonom r (g.headD ([], 0)).1 ≤ rawToMonom r t.1) ∧
    (∀ st ∈ (cpcLocalDiv D ((r, idxPts), μ)).2,
      RawMonom.WF r st.1.1 ∧ st.1.2 ≠ 0 ∧ st.2 ∈ (fglmOnIdxPts D (r, idxPts)).1 ∧
      st.1.1.length + (st.2.headD ([], 0)).1.length ≤ μ.length ∧
      _root_.MonomialOrder.degLex.toSyn
        (rawToMonom r st.1.1 + rawToMonom r (st.2.headD ([], 0)).1) ≤
        _root_.MonomialOrder.degLex.toSyn (rawToMonom r μ)) ∧
    monomial (rawToMonom r μ) (1 : ℚ) = rawToMvPoly r (cpcLocalDiv D ((r, idxPts), μ)).1 +
      ((cpcLocalDiv D ((r, idxPts), μ)).2.map
        fun st ↦ monomial (rawToMonom r st.1.1) st.1.2 * rawToMvPoly r st.2).sum := by
  set pts := idxPts.map fun row ↦ row.map fun a ↦ (domList D).getD a 0
  have hpts_ne : pts ≠ [] := fun h ↦ hidx_ne (by simpa [pts] using h)
  have hfg := (fglmRun_spec r hpts_ne).2.1
  set locG := (fglmRun r pts).1
  set d := μ.length
  obtain ⟨hmons_mem, hmons_sort, _⟩ := enumMonomsUpTo_spec r d
  set mons := (enumMonomsUpTo r d).reverse
  have hmons_desc : mons.Pairwise (fun a b ↦ rawMonomLt b a = true) :=
    List.pairwise_reverse.2 hmons_sort
  let stepFn := fun (st : RawPoly × List ((RawMonom × ℚ) × RawPoly)) (τ : RawMonom) ↦
    let c := rawPolyCoeff st.1 τ
    if c = 0 then st
    else match locG.find? (fun g ↦ (rawMonomDiv τ (g.headD ([], 0)).1).isSome) with
      | none => st
      | some g =>
          let ν := (rawMonomDiv τ (g.headD ([], 0)).1).getD []
          (rawPolySub st.1 (rawPolyMonomMul c ν g), st.2 ++ [((ν, c), g)])
  have hle_of_nlt : ∀ {a b : RawMonom}, RawMonom.WF r a → RawMonom.WF r b →
      ¬ rawMonomLt b a = true →
      _root_.MonomialOrder.degLex.toSyn (rawToMonom r a) ≤
        _root_.MonomialOrder.degLex.toSyn (rawToMonom r b) := fun {a b} ha hb hn ↦ by
    rcases rawMonomLt_trichotomy a b with h1 | rfl | h2
    · exact ((rawMonomLt_iff_degLex_lt ha hb).1 h1).le
    · exact le_rfl
    · exact absurd h2 hn
  have hinv : ∀ pref, pref <+: mons →
      let st := pref.foldl stepFn ([(μ, 1)], [])
      RawPoly.WF r st.1 ∧
      (∀ t ∈ st.1, t.1.length ≤ d ∧ ¬ rawMonomLt μ t.1 = true) ∧
      (∀ τ ∈ pref, rawPolyCoeff st.1 τ ≠ 0 →
        ∀ g ∈ locG, ¬ rawToMonom r (g.headD ([], 0)).1 ≤ rawToMonom r τ) ∧
      (∀ s ∈ st.2, RawMonom.WF r s.1.1 ∧ s.1.2 ≠ 0 ∧ s.2 ∈ locG ∧
        s.1.1.length + (s.2.headD ([], 0)).1.length ≤ d ∧
        _root_.MonomialOrder.degLex.toSyn
          (rawToMonom r s.1.1 + rawToMonom r (s.2.headD ([], 0)).1) ≤
          _root_.MonomialOrder.degLex.toSyn (rawToMonom r μ)) ∧
      monomial (rawToMonom r μ) (1 : ℚ) = rawToMvPoly r st.1 +
        (st.2.map fun s ↦ monomial (rawToMonom r s.1.1) s.1.2 * rawToMvPoly r s.2).sum := by
    intro pref hpref
    induction pref using List.reverseRecOn with
    | nil =>
      refine ⟨⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨hμ, one_ne_zero⟩,
          List.pairwise_singleton _ _⟩,
        fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨le_rfl, by simp [rawMonomLt_irrefl]⟩,
        by simp, by simp, by simp [rawToMvPoly_singleton]⟩
    | append_singleton ps τ ih =>
      obtain ⟨rest, hfull⟩ := hpref
      obtain ⟨hwf, htb, hdone, hsteps, heq⟩ := ih ⟨τ :: rest, by simpa using hfull⟩
      set st := ps.foldl stepFn ([(μ, 1)], [])
      have hτ_mons : τ ∈ enumMonomsUpTo r d := by
        have hτm : τ ∈ mons := by rw [← hfull]; simp
        exact List.mem_reverse.1 hτm
      obtain ⟨hτ_wf, hτ_le⟩ := (hmons_mem τ).1 hτ_mons
      have hps_gt : ∀ τ' ∈ ps, rawMonomLt τ τ' = true := fun τ' hτ' ↦
        (List.pairwise_append.1
          (hmons_desc.sublist (List.IsPrefix.sublist ⟨rest, hfull⟩))).2.2 τ' hτ' τ (by simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepFn]
      set c := rawPolyCoeff st.1 τ
      have hc_eq : c = (rawToMvPoly r st.1).coeff (rawToMonom r τ) :=
        rawPolyCoeff_spec hwf hτ_wf
      by_cases hc0 : c = 0
      · simp only [hc0, ↓reduceIte]
        refine ⟨hwf, htb, fun τ' hτ' hnz ↦ ?_, hsteps, heq⟩
        rcases List.mem_append.1 hτ' with h1 | h2
        · exact hdone τ' h1 hnz
        · rw [List.mem_singleton.1 h2] at hnz; exact absurd hc0 hnz
      · simp only [hc0, ↓reduceIte]
        have hτ_in_st : (τ, c) ∈ st.1 := mem_of_rawPolyCoeff_ne_zero hc0
        have hτ_syn := hle_of_nlt hτ_wf hμ (htb (τ, c) hτ_in_st).2
        cases hf : locG.find? (fun g ↦ (rawMonomDiv τ (g.headD ([], 0)).1).isSome) with
        | none =>
          refine ⟨hwf, htb, fun τ' hτ' hnz ↦ ?_, hsteps, heq⟩
          rcases List.mem_append.1 hτ' with h1 | h2
          · exact hdone τ' h1 hnz
          · rw [List.mem_singleton.1 h2]
            intro g hg hdiv
            obtain ⟨hgw, ql, _, rfl, _, _, _, _⟩ := hfg g hg
            have hsome :=
              (rawMonomDiv_isSome_iff hτ_wf (hgw.1 (ql, 1) List.mem_cons_self).1).2 hdiv
            exact absurd hsome (List.find?_eq_none.1 hf _ hg)
        | some g =>
          have hgm : g ∈ locG := List.mem_of_find?_eq_some hf
          have hsome : (rawMonomDiv τ (g.headD ([], 0)).1).isSome = true := by
            simpa using List.find?_some hf
          obtain ⟨hgw, ql, tl, rfl, _, _, _, htl⟩ := hfg g hgm
          dsimp only [List.headD_cons] at hsome ⊢
          have hqw : RawMonom.WF r ql := (hgw.1 (ql, 1) List.mem_cons_self).1
          obtain ⟨ν, hν_eq⟩ := Option.isSome_iff_exists.1 hsome
          obtain ⟨hνw, hνm', hνl⟩ := (rawMonomDiv_spec hτ_wf hqw).1 ν hν_eq
          have hνm : rawToMonom r ν + rawToMonom r ql = rawToMonom r τ :=
            (add_comm _ _).trans hνm'
          simp only [hν_eq, Option.getD_some]
          obtain ⟨hmw, hmm⟩ := rawPolyMonomMul_spec c hνw hgw
          obtain ⟨hsw, hsm⟩ := rawPolySub_spec hwf hmw
          have hsub_coeff_τ : (rawToMvPoly r (rawPolyMonomMul c ν ((ql, 1) :: tl))).coeff
              (rawToMonom r τ) = c := by
            rw [hmm, ← hνm]
            have hcons_eq : rawToMvPoly r ((ql, (1 : ℚ)) :: tl) =
                monomial (rawToMonom r ql) 1 + rawToMvPoly r tl :=
              rawToMvPoly_cons r (ql, 1) tl
            rw [hcons_eq, mul_add]
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, monomial_mul_monomial,
              mul_one, coeff_monomial, ↓reduceIte]
            have h0 : ∀ ls : RawPoly, (∀ t ∈ ls, t ∈ tl) →
                (monomial (rawToMonom r ν) c * rawToMvPoly r ls).coeff
                  (rawToMonom r ν + rawToMonom r ql) = 0 := by
              intro ls; induction ls with
              | nil => simp [rawToMvPoly_nil]
              | cons t ts iht =>
                intro hls
                rw [rawToMvPoly_cons, mul_add]
                simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                  iht fun u hu ↦ hls u (List.mem_cons_of_mem _ hu), add_zero,
                  monomial_mul_monomial, coeff_monomial]
                rw [ite_eq_right]
                intro hadd
                have htm := hls t List.mem_cons_self
                have htw := (hgw.1 t (List.mem_cons_of_mem _ htm)).1
                have hlt := (rawMonomLt_iff_degLex_lt htw hqw).1 (htl t htm).2
                exact hlt.ne (congrArg _ (add_left_cancel hadd))
            rw [h0 tl fun _ h ↦ h, add_zero]
          have hsub_syn : ∀ α ∈ (rawToMvPoly r (rawPolyMonomMul c ν ((ql, 1) :: tl))).support,
              _root_.MonomialOrder.degLex.toSyn α ≤
                _root_.MonomialOrder.degLex.toSyn (rawToMonom r τ) := fun α hα ↦ by
            have hgnz := (rawToMvPoly_cons_leading hgw).1
            have hmnz : (monomial (rawToMonom r ν) c : MvPolynomial (Fin r) ℚ) ≠ 0 := by
              simp [hc0]
            rw [hmm] at hα
            calc _root_.MonomialOrder.degLex.toSyn α
                ≤ _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree
                    (monomial (rawToMonom r ν) c * rawToMvPoly r ((ql, 1) :: tl))) :=
                  _root_.MonomialOrder.degLex.le_degree hα
              _ = _root_.MonomialOrder.degLex.toSyn (rawToMonom r τ) := by
                  rw [_root_.MonomialOrder.degLex.degree_mul hmnz hgnz,
                    _root_.MonomialOrder.degLex.degree_monomial, ite_eq_right hc0,
                    (rawToMvPoly_cons_leading hgw).2.1, hνm]
          set cur' := rawPolySub st.1 (rawPolyMonomMul c ν ((ql, 1) :: tl))
          refine ⟨hsw, fun t ht ↦ ?_, fun τ' hτ' hnz ↦ ?_, fun s hs ↦ ?_, ?_⟩
          · obtain ⟨htw, _⟩ := hsw.1 t ht
            have htc : (rawToMvPoly r cur').coeff (rawToMonom r t.1) ≠ 0 := by
              rw [← rawPolyCoeff_spec hsw htw, (rawPolyCoeff_of_mem hsw ht).1]
              exact (hsw.1 t ht).2
            rw [hsm] at htc
            rcases Finset.mem_union.1 (support_sub _ _ _ (mem_support_iff.2 htc)) with h1 | h2
            · have hc1 := coeff_rawToMvPoly_of_wf hwf (rawToMonom r t.1)
              rw [monomToRaw_rawToMonom htw] at hc1
              cases hf1 : st.1.find? (fun x ↦ decide (x.1 = t.1)) with
              | none => rw [hf1] at hc1; exact absurd hc1 (mem_support_iff.1 h1)
              | some x =>
                have hxe : x.1 = t.1 := by simpa using List.find?_some hf1
                exact hxe ▸ htb x (List.mem_of_find?_eq_some hf1)
            · have hts := (hsub_syn _ h2).trans hτ_syn
              have hlen_le : t.1.length ≤ d := by
                have hdle := degree_le_of_degLex_le hts
                rwa [degree_rawToMonom htw, degree_rawToMonom hμ] at hdle
              exact ⟨hlen_le, fun hlt ↦ not_lt_of_ge hts
                ((rawMonomLt_iff_degLex_lt hμ htw).1 hlt)⟩
          · rcases List.mem_append.1 hτ' with h1 | h2
            · have hgt : rawMonomLt τ τ' = true := hps_gt τ' h1
              have hτ'_wf := ((hmons_mem τ').1 (List.mem_reverse.1
                (show τ' ∈ mons by
                  rw [← hfull]; exact List.mem_append_left _ (List.mem_append_left _ h1)))).1
              have hsub0 : (rawToMvPoly r (rawPolyMonomMul c ν ((ql, 1) :: tl))).coeff
                  (rawToMonom r τ') = 0 := by
                by_contra hsnz
                exact not_lt_of_ge (hsub_syn _ (mem_support_iff.2 hsnz))
                  ((rawMonomLt_iff_degLex_lt hτ_wf hτ'_wf).1 hgt)
              have hsame : rawPolyCoeff cur' τ' = rawPolyCoeff st.1 τ' := by
                rw [rawPolyCoeff_spec hsw hτ'_wf, hsm, coeff_sub, hsub0, sub_zero,
                  ← rawPolyCoeff_spec hwf hτ'_wf]
              exact hdone τ' h1 (hsame ▸ hnz)
            · rw [List.mem_singleton.1 h2] at hnz
              exact absurd (by rw [rawPolyCoeff_spec hsw hτ_wf, hsm, coeff_sub, ← hc_eq,
                hsub_coeff_τ, sub_self]) hnz
          · rcases List.mem_append.1 hs with h1 | h2
            · exact hsteps s h1
            · rw [List.mem_singleton.1 h2]
              exact ⟨hνw, hc0, hgm, hνl.trans_le hτ_le, hνm.symm ▸ hτ_syn⟩
          · rw [heq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              hsm, hmm]; ring
  obtain ⟨hwf, htb, hdone, hsteps, heq⟩ := hinv mons (List.prefix_refl mons)
  refine ⟨hwf, fun t ht ↦ ⟨(htb t ht).1, (htb t ht).2, ?_⟩, hsteps, heq⟩
  have htw := (hwf.1 t ht).1
  have htm : t.1 ∈ mons := List.mem_reverse.2 ((hmons_mem t.1).2 ⟨htw, (htb t ht).1⟩)
  refine hdone t.1 htm (by
    rw [(rawPolyCoeff_of_mem hwf ht).1]; exact (rawPolyCoeff_of_mem hwf ht).2)

/-- A single sparse polynomial term `(monom, coeff)`. -/
abbrev RawTerm : Type := RawMonom × ℚ

/-- Binary encoding of a single term `(monom, coeff)`. -/
abbrev encRawTerm : RawTerm ↪ List Bool := encPair encRawMonom encRat

/-- Binary encoding of a single certificate pair `(cofactor, generator)`. -/
abbrev encRawCertEntry : (RawPoly × RawPoly) ↪ List Bool := encPair encRawPoly encRawPoly

/-- Encoding for `cpcLocalDiv` inputs `((r, idxPts), μ_loc)`. -/
abbrev encFGLMDivIn : ((ℕ × List (List ℕ)) × RawMonom) ↪ List Bool :=
  encPair encFGLMIdx encRawMonom

/-- Encoding of a local division result `(rem_loc, steps)`. -/
abbrev encFGLMDivOut : (RawPoly × List ((RawMonom × ℚ) × RawPoly)) ↪ List Bool :=
  encPair encRawPoly (encList (encPair encRawTerm encRawPoly))

/-- Constant encoded-length bound (depending only on `m = D.card` and `d`, independent of `n`)
for all valid local CPC division queries `((r, idxPts), μ_loc)` with `μ_loc.length ≤ d`. -/
@[expose]
def fglmDivBound (m d : ℕ) : ℕ :=
  2 * fglmIdxBound m + 1 + d * (2 * m.factorial + 1)

private noncomputable def boundedDivTbl
    (f : ((ℕ × List (List ℕ)) × RawMonom) → RawPoly × List (RawTerm × RawPoly)) (B : ℕ) :
    List (List Bool × (RawPoly × List (RawTerm × RawPoly))) := by
  classical
  let words : Finset (List Bool) := (Finset.range (B + 1)).biUnion fun len ↦
    (Finset.univ : Finset (Fin len → Bool)).image List.ofFn
  exact words.toList.filterMap fun w ↦
    if h : ∃ a, encFGLMDivIn a = w then some (w, f h.choose) else none

private noncomputable def boundedDivLookup
    (f : ((ℕ × List (List ℕ)) × RawMonom) → RawPoly × List (RawTerm × RawPoly)) (B : ℕ)
    (inp : (ℕ × List (List ℕ)) × RawMonom) : RawPoly × List (RawTerm × RawPoly) :=
  (((boundedDivTbl f B).find? fun kv ↦ decide (kv.1 = encFGLMDivIn inp)).map Prod.snd).getD
    ([], [])

/-- Constant-time polynomial-time lookup table computing `cpcLocalDiv D` on all CPC classes and
all monomials of degree `≤ d`. -/
noncomputable def cpcLocalDivLookup (D : Finset ℚ) (d : ℕ)
    (inp : (ℕ × List (List ℕ)) × RawMonom) :
    RawPoly × List ((RawMonom × ℚ) × RawPoly) :=
  boundedDivLookup (cpcLocalDiv D) (fglmDivBound D.card d) inp

private theorem finite_div_out_bounds {α : Type}
    (lkp : α → RawPoly × List (RawTerm × RawPoly))
    (outsL : List (RawPoly × List (RawTerm × RawPoly)))
    (hout_mem : ∀ inp, lkp inp ∈ outsL) :
    ∃ Δ M L : ℕ, 1 ≤ Δ ∧ 1 ≤ M ∧ 1 ≤ L ∧
      ∀ inp,
        let out := lkp inp
        out.1.length ≤ L ∧ out.2.length ≤ L ∧
        (∀ t ∈ out.1, t.2.den ∣ Δ ∧ t.2.num.natAbs ≤ M) ∧
        (∀ s ∈ out.2, s.1.2.den ∣ Δ ∧ s.1.2.num.natAbs ≤ M ∧
          s.2.length ≤ L ∧ ∀ t ∈ s.2, t.2.den ∣ Δ ∧ t.2.num.natAbs ≤ M) := by
  let allRats : List ℚ := outsL.flatMap fun out ↦
    out.1.map Prod.snd ++ out.2.flatMap fun s ↦ s.1.2 :: s.2.map Prod.snd
  let Δ : ℕ := allRats.foldl (fun acc q ↦ Nat.lcm acc q.den) 1
  let M : ℕ := allRats.foldl (fun acc q ↦ max acc q.num.natAbs) 1
  let L : ℕ := outsL.foldl (fun acc out ↦
    max acc (max out.1.length (max out.2.length
      (out.2.foldl (fun a s ↦ max a s.2.length) 1)))) 1
  have hΔ_spec : 1 ≤ Δ ∧ ∀ q ∈ allRats, q.den ∣ Δ := by
    have haux : ∀ (ls : List ℚ) (a : ℕ), 1 ≤ a →
        let res := ls.foldl (fun acc q ↦ Nat.lcm acc q.den) a
        1 ≤ res ∧ a ∣ res ∧ ∀ q ∈ ls, q.den ∣ res := by
      intro ls; induction ls with
      | nil => intro a ha; exact ⟨ha, dvd_refl a, by simp⟩
      | cons q qs ih =>
        intro a ha
        obtain ⟨h1, hd, hall⟩ :=
          ih _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ha) q.den_nz))
        refine ⟨h1, (Nat.dvd_lcm_left a q.den).trans hd, fun x hx ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxm
        · exact (Nat.dvd_lcm_right a x.den).trans hd
        · exact hall x hxm
    obtain ⟨h1, _, h2⟩ := haux allRats 1 le_rfl; exact ⟨h1, h2⟩
  have hmax_fold : ∀ {β} (ls : List β) (f : β → ℕ) (a : ℕ),
      a ≤ ls.foldl (fun acc x ↦ max acc (f x)) a ∧
      ∀ x ∈ ls, f x ≤ ls.foldl (fun acc x ↦ max acc (f x)) a := by
    intro β ls f; induction ls with
    | nil => intro a; exact ⟨le_rfl, by simp⟩
    | cons x xs ih =>
      intro a; obtain ⟨h1, h2⟩ := ih (max a (f x))
      refine ⟨(le_max_left _ _).trans h1, fun y hy ↦ ?_⟩
      rcases List.mem_cons.1 hy with rfl | hym
      · exact (le_max_right _ _).trans h1
      · exact h2 y hym
  obtain ⟨hM1, hMall⟩ := hmax_fold allRats (fun q ↦ q.num.natAbs) 1
  obtain ⟨hL1, hLall⟩ := hmax_fold outsL (fun out ↦ max out.1.length (max out.2.length
    (out.2.foldl (fun a s ↦ max a s.2.length) 1))) 1
  refine ⟨Δ, M, L, hΔ_spec.1, hM1, hL1, fun inp ↦ ?_⟩
  have hm := hout_mem inp
  set out := lkp inp
  have hLo := hLall out hm
  have hrat_in : ∀ q, (∃ t ∈ out.1, t.2 = q) ∨ (∃ s ∈ out.2, s.1.2 = q ∨ ∃ t ∈ s.2, t.2 = q) →
      q ∈ allRats := by
    intro q hq; refine List.mem_flatMap.2 ⟨out, hm, List.mem_append.2 ?_⟩
    rcases hq with ⟨t, ht, rfl⟩ | ⟨s, hs, hsq⟩
    · exact Or.inl (List.mem_map_of_mem ht)
    · refine Or.inr (List.mem_flatMap.2 ⟨s, hs, ?_⟩)
      rcases hsq with rfl | ⟨t, ht, rfl⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ht)
  exact ⟨(le_max_left _ _).trans hLo,
    (le_max_left _ _).trans ((le_max_right _ _).trans hLo),
    fun t ht ↦ ⟨hΔ_spec.2 t.2 (hrat_in t.2 (Or.inl ⟨t, ht, rfl⟩)),
      hMall t.2 (hrat_in t.2 (Or.inl ⟨t, ht, rfl⟩))⟩,
    fun s hs ↦ ⟨hΔ_spec.2 s.1.2 (hrat_in s.1.2 (Or.inr ⟨s, hs, Or.inl rfl⟩)),
      hMall s.1.2 (hrat_in s.1.2 (Or.inr ⟨s, hs, Or.inl rfl⟩)),
      ((hmax_fold out.2 (fun s ↦ s.2.length) 1).2 s hs).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hLo)),
      fun t ht ↦ ⟨hΔ_spec.2 t.2 (hrat_in t.2 (Or.inr ⟨s, hs, Or.inr ⟨t, ht, rfl⟩⟩)),
        hMall t.2 (hrat_in t.2 (Or.inr ⟨s, hs, Or.inr ⟨t, ht, rfl⟩⟩))⟩⟩⟩

private theorem boundedDivLookup_spec
    (f : ((ℕ × List (List ℕ)) × RawMonom) → RawPoly × List (RawTerm × RawPoly))
    (hf_wf : ∀ (r : ℕ) (idxPts : List (List ℕ)) (μ : RawMonom), RawMonom.WF r μ →
      RawPoly.WF r (f ((r, idxPts), μ)).1 ∧
      ∀ u ∈ (f ((r, idxPts), μ)).1, u.1.length ≤ μ.length)
    (B : ℕ) :
    ComputableInPolyTime (boundedDivLookup f B) encFGLMDivIn encFGLMDivOut ∧
    (∀ inp, (encFGLMDivIn inp).length ≤ B → boundedDivLookup f B inp = f inp) ∧
    (∀ (r : ℕ) (idxPts : List (List ℕ)) (μ : RawMonom), RawMonom.WF r μ →
      RawPoly.WF r (boundedDivLookup f B ((r, idxPts), μ)).1 ∧
      ∀ u ∈ (boundedDivLookup f B ((r, idxPts), μ)).1, u.1.length ≤ μ.length) ∧
    (∃ Δ M L : ℕ, 1 ≤ Δ ∧ 1 ≤ M ∧ 1 ≤ L ∧
      ∀ inp,
        let out := boundedDivLookup f B inp
        out.1.length ≤ L ∧ out.2.length ≤ L ∧
        (∀ t ∈ out.1, t.2.den ∣ Δ ∧ t.2.num.natAbs ≤ M) ∧
        (∀ s ∈ out.2, s.1.2.den ∣ Δ ∧ s.1.2.num.natAbs ≤ M ∧
          s.2.length ≤ L ∧ ∀ t ∈ s.2, t.2.den ∣ Δ ∧ t.2.num.natAbs ≤ M)) := by
  let tbl := boundedDivTbl f B
  have hlkp_poly : ComputableInPolyTime (boundedDivLookup f B) encFGLMDivIn encFGLMDivOut := by
    let encKV := encPair encBits encFGLMDivOut
    have henc_id : ComputableInPolyTime (fun x ↦ encFGLMDivIn x) encFGLMDivIn encBits :=
      ComputableInPolyTime.of_eq fun _ ↦ rfl
    have hf := ComputableInPolyTime.findWith
      ((ComputableInPolyTime.snd encBits encKV).fst'.decide_eq'
        (ComputableInPolyTime.fst encBits encKV))
      ComputableInPolyTime.id' (ComputableInPolyTime.const tbl)
    have hmap := (hf.optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encKV) ([], ([], [])))).snd'
    exact (hmap.comp henc_id).of_enc_eq fun inp ↦
      congrArg encFGLMDivOut (by
        dsimp only [boundedDivLookup, Function.comp_apply]
        cases (boundedDivTbl f B).find? _ <;> rfl)
  have htbl_spec : ∀ kv ∈ tbl, kv.1.length ≤ B ∧ ∀ inp, kv.1 = encFGLMDivIn inp → kv.2 = f inp := by
    classical
    intro kv hkv
    obtain ⟨w, hwm, hwopt⟩ := List.mem_filterMap.1 hkv
    by_cases hex : ∃ a, encFGLMDivIn a = w
    · rw [dite_eq_left hex] at hwopt; injection hwopt with hkv_eq
      subst hkv_eq
      obtain ⟨len, hlen, hwi⟩ := Finset.mem_biUnion.1 (Finset.mem_toList.1 hwm)
      obtain ⟨fn, _, hfn⟩ := Finset.mem_image.1 hwi
      refine ⟨?_, fun inp hwe ↦ ?_⟩
      · dsimp only; rw [← hfn, List.length_ofFn]
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hlen)
      · rw [show hex.choose = inp from encFGLMDivIn.injective (hex.choose_spec.trans hwe)]
    · rw [dite_eq_right hex] at hwopt; cases hwopt
  have hlkp_le : ∀ inp, (encFGLMDivIn inp).length ≤ B →
      boundedDivLookup f B inp = f inp := fun inp hle ↦ by
    classical
    have hw : encFGLMDivIn inp ∈ (Finset.range (B + 1)).biUnion fun len ↦
        (Finset.univ : Finset (Fin len → Bool)).image List.ofFn :=
      Finset.mem_biUnion.2 ⟨(encFGLMDivIn inp).length, Finset.mem_range.2 (Nat.lt_succ_of_le hle),
        Finset.mem_image.2 ⟨(encFGLMDivIn inp).get, Finset.mem_univ _,
          List.ofFn_get (encFGLMDivIn inp)⟩⟩
    have hex : ∃ a, encFGLMDivIn a = encFGLMDivIn inp := ⟨inp, rfl⟩
    have hmem : (encFGLMDivIn inp, f inp) ∈ tbl := List.mem_filterMap.2
      ⟨encFGLMDivIn inp, Finset.mem_toList.2 hw, by
        rw [dite_eq_left hex, show hex.choose = inp from encFGLMDivIn.injective hex.choose_spec]⟩
    dsimp only [boundedDivLookup]
    cases hfind : tbl.find? (fun kv ↦ decide (kv.1 = encFGLMDivIn inp)) with
    | none => exact absurd (List.find?_eq_none.1 hfind _ hmem) (by simp)
    | some kv =>
      have hfb := List.find?_some hfind
      exact (htbl_spec kv (List.mem_of_find?_eq_some hfind)).2 inp (of_decide_eq_true hfb)
  have hwf_all : ∀ (r : ℕ) (idxPts : List (List ℕ)) (μ : RawMonom), RawMonom.WF r μ →
      RawPoly.WF r (boundedDivLookup f B ((r, idxPts), μ)).1 ∧
      ∀ u ∈ (boundedDivLookup f B ((r, idxPts), μ)).1, u.1.length ≤ μ.length := by
    intro r idxPts μ hμ; dsimp only [boundedDivLookup]
    cases hfind : tbl.find? (fun kv ↦ decide (kv.1 = encFGLMDivIn ((r, idxPts), μ))) with
    | none => exact ⟨⟨by simp, .nil⟩, by simp⟩
    | some kv =>
      have hfb := List.find?_some hfind
      dsimp only [Option.map_some, Option.getD_some]
      rw [(htbl_spec kv (List.mem_of_find?_eq_some hfind)).2 _ (of_decide_eq_true hfb)]
      exact hf_wf r idxPts μ hμ
  have hout_mem : ∀ inp, boundedDivLookup f B inp ∈ ([], []) :: tbl.map Prod.snd := fun inp ↦ by
    dsimp only [boundedDivLookup]
    cases hfind : tbl.find? (fun kv ↦ decide (kv.1 = encFGLMDivIn inp)) with
    | none => exact List.mem_cons_self
    | some kv =>
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hfind))
  exact ⟨hlkp_poly, hlkp_le, hwf_all, finite_div_out_bounds _ _ hout_mem⟩

/-- `cpcLocalDivLookup D d` runs in polynomial time, agrees with `cpcLocalDiv D` on all valid
queries, preserves `RawPoly.WF` unconditionally, and has uniform constant denominator LCM `Δ ≥ 1`,
numerator bound `M ≥ 1`, and length bound `L ≥ 1` depending only on `D` and `d`. -/
theorem cpcLocalDivLookup_spec (D : Finset ℚ) (d : ℕ) :
    ComputableInPolyTime (cpcLocalDivLookup D d) encFGLMDivIn encFGLMDivOut ∧
    (∀ (r : ℕ) (idxPts : List (List ℕ)) (μ : RawMonom),
      r ≤ D.card.factorial → idxPts.length ≤ D.card →
      (∀ row ∈ idxPts, row.length = r ∧ ∀ a ∈ row, a < D.card) →
      RawMonom.WF r μ → μ.length ≤ d →
      cpcLocalDivLookup D d ((r, idxPts), μ) = cpcLocalDiv D ((r, idxPts), μ)) ∧
    (∀ (r : ℕ) (idxPts : List (List ℕ)) (μ : RawMonom), RawMonom.WF r μ →
      RawPoly.WF r (cpcLocalDivLookup D d ((r, idxPts), μ)).1 ∧
      ∀ u ∈ (cpcLocalDivLookup D d ((r, idxPts), μ)).1, u.1.length ≤ μ.length) ∧
    (∃ Δ M L : ℕ, 1 ≤ Δ ∧ 1 ≤ M ∧ 1 ≤ L ∧
      ∀ inp,
        (cpcLocalDivLookup D d inp).1.length ≤ L ∧ (cpcLocalDivLookup D d inp).2.length ≤ L ∧
        (∀ t ∈ (cpcLocalDivLookup D d inp).1, t.2.den ∣ Δ ∧ t.2.num.natAbs ≤ M) ∧
        (∀ s ∈ (cpcLocalDivLookup D d inp).2, s.1.2.den ∣ Δ ∧ s.1.2.num.natAbs ≤ M ∧
          s.2.length ≤ L ∧ ∀ t ∈ s.2, t.2.den ∣ Δ ∧ t.2.num.natAbs ≤ M)) := by
  obtain ⟨hpoly, hle, hwf, hbnd⟩ := boundedDivLookup_spec (cpcLocalDiv D)
    (fun _ idxPts _ hμ ↦ cpcLocalDiv_wf_of_wf D idxPts hμ) (fglmDivBound D.card d)
  refine ⟨hpoly, fun r idxPts μ hr hlen hrows hμ hμd ↦ hle _ ?_, hwf, hbnd⟩
  set m := D.card
  have h1 : (encFGLMIdx (r, idxPts)).length ≤ fglmIdxBound m :=
    length_encFGLMIdx_le_fglmIdxBound hr hlen hrows
  have h2 : (encRawMonom μ).length ≤ d * (2 * m.factorial + 1) :=
    (length_encList_le encUnary μ (b := m.factorial) fun x hx ↦ by
      simpa using (hμ.2 x hx).le.trans hr).trans (Nat.mul_le_mul_right _ hμd)
  rw [encFGLMDivIn, length_encPair, fglmDivBound]; dsimp only
  exact Nat.add_le_add (by omega) h2

end LocalDivision

/-! ### Two-stage membership certificate finder (`dualDiscProveRaw`) -/

section CertificateFinderDefs

/-- Multiply a `RawPoly` by a short `RawPoly` `tv` (length `≤ 2` in Stage 1). -/
@[expose]
def rawPolyMulSmall (p tv : RawPoly) : RawPoly :=
  tv.foldl (fun acc t ↦ rawPolyAdd acc (rawPolyMonomMul t.2 t.1 p)) []

/-- Fold characterization of `rawPolyMulSmall`. -/
theorem rawPolyMulSmall_eq_foldl (p tv : RawPoly) :
    rawPolyMulSmall p tv =
      tv.foldl (fun acc t ↦ rawPolyAdd acc (rawPolyMonomMul t.2 t.1 p)) [] := rfl

/-- Linear substitution table `[(j, (g_j, tail_j)), …]` for all non-representative variables `j`:
singletons (`X p - a ↦ a`), size-2 non-reps (`X j - α X r - β ↦ α X r + β`), and CPC non-reps
(`X j - X r ↦ X r`). -/
@[expose]
def buildLinSubTable (dl : List ℚ) (n m : ℕ) (net : RawNet) :
    List (ℕ × (RawPoly × RawPoly)) :=
  let singL := (singletonRawVars n m net).map fun pa ↦
    let a := dl.getD pa.2 0
    (pa.1, (rawDomainPoly pa.1 [a], rawPolyConst a))
  let s2L := (size2RawClasses n m net).flatMap fun e ↦
    let r := e.getLastD 0
    let sr := netDomIndices n m net r
    let b1i := sr.getD 0 0; let b2i := sr.getD 1 0
    let b1 := dl.getD b1i 0; let b2 := dl.getD b2i 0
    (e.filter fun j ↦ decide (j ≠ r)).map fun j ↦
      let a1 := dl.getD (netPermPartner n m net r j b1i) 0
      let a2 := dl.getD (netPermPartner n m net r j b2i) 0
      let α : ℚ := (a2 - a1) / (b2 - b1)
      let β : ℚ := a1 - α * b1
      (j, (rawLinePoly j r a1 b1 a2 b2, rawPolyAdd (rawPolyMonom [r] α) (rawPolyConst β)))
  let cpcL := (cpcRawClasses n m net).flatMap fun xi ↦
    (cpcColumnSplit n m net xi).1.map fun jr ↦
      (jr.1, ([([jr.1], (1 : ℚ)), ([jr.2], (-1 : ℚ))], [([jr.2], (1 : ℚ))]))
  singL ++ s2L ++ cpcL

/-- Stage 1 on a single term `(μ, c)` (truncated to `d` steps since `μ.length ≤ d`): eliminates all
non-representative variables using `linTbl`. -/
@[expose]
def elimLinTerm (d : ℕ) (linTbl : List (ℕ × (RawPoly × RawPoly))) (t : RawTerm) :
    RawPoly × RawCert :=
  let μ := t.1
  let k := min μ.length d
  (List.range k).foldl
    (fun st i ↦
      let v := μ.getD i 0
      let suff := μ.drop (i + 1)
      match linTbl.find? (fun entry ↦ entry.1 == v) with
      | none => (rawPolyMonomMul 1 [v] st.1, st.2)
      | some entry =>
          let gv := entry.2.1
          let tv := entry.2.2
          let cof := rawPolyMonomMul 1 suff st.1
          let cert' := if cof.isEmpty then st.2 else st.2 ++ [(cof, gv)]
          (rawPolyMulSmall st.1 tv, cert'))
    (rawPolyConst t.2, [])

/-- Fold characterization of `elimLinTerm`. -/
theorem elimLinTerm_eq_foldl (d : ℕ) (linTbl : List (ℕ × (RawPoly × RawPoly))) (t : RawTerm) :
    elimLinTerm d linTbl t =
      (List.range (min t.1.length d)).foldl
        (fun st i ↦
          let v := t.1.getD i 0
          let suff := t.1.drop (i + 1)
          match linTbl.find? (fun entry ↦ entry.1 == v) with
          | none => (rawPolyMonomMul 1 [v] st.1, st.2)
          | some entry =>
              let cof := rawPolyMonomMul 1 suff st.1
              (rawPolyMulSmall st.1 entry.2.2,
                if cof.isEmpty then st.2 else st.2 ++ [(cof, entry.2.1)]))
        (rawPolyConst t.2, []) := rfl

/-- Split a global monomial `τ : RawMonom` against a sorted list `Y : List ℕ` into
`(τ_loc, τ_out)` where `τ_loc` has indices `i < Y.length` and `τ_out` has variables `∉ Y`. -/
@[expose]
def splitMonomOnY (Y : List ℕ) (τ : RawMonom) : RawMonom × RawMonom :=
  let loc := τ.filterMap fun v ↦ (List.range Y.length).find? fun i ↦ Y.getD i 0 == v
  let out := τ.filter fun v ↦ !(Y.any fun y ↦ y == v)
  (loc, out)

/-- Pair characterization of `splitMonomOnY`. -/
theorem splitMonomOnY_eq_pair (Y : List ℕ) (τ : RawMonom) :
    splitMonomOnY Y τ =
      (τ.filterMap (fun v ↦ (List.range Y.length).find? fun i ↦ Y.getD i 0 == v),
       τ.filter fun v ↦ !(Y.any fun y ↦ y == v)) := rfl

/-- Reduce a single term `(τ, c')` modulo one CPC block `(Y, idxPts)` using `cpcLocalDivLookup`. -/
@[expose]
noncomputable def reduceTermOneCPC (D : Finset ℚ) (d : ℕ) (blk : List ℕ × List (List ℕ))
    (t : RawTerm) : RawPoly × RawCert :=
  let Y := blk.1; let idxPts := blk.2
  let sp := splitMonomOnY Y t.1
  let loc := sp.1; let out := sp.2
  if loc.isEmpty then ([t], [])
  else
    let res := cpcLocalDivLookup D d ((Y.length, idxPts), loc)
    let remP := rawPolyMonomMul t.2 out (embedRawPoly Y res.1)
    let newC : RawCert := res.2.filterMap fun s ↦
      let q := t.2 * s.1.2
      let cof := rawPolyMonom (rawMonomMul out (embedRawMonom Y s.1.1)) q
      if cof.isEmpty then none else some (cof, embedRawPoly Y s.2)
    (remP, newC)

/-- Conditional characterization of `reduceTermOneCPC`. -/
theorem reduceTermOneCPC_eq_ite (D : Finset ℚ) (d : ℕ) (blk : List ℕ × List (List ℕ))
    (t : RawTerm) :
    reduceTermOneCPC D d blk t =
      let sp := splitMonomOnY blk.1 t.1
      if sp.1.isEmpty then ([t], [])
      else
        let res := cpcLocalDivLookup D d ((blk.1.length, blk.2), sp.1)
        (rawPolyMonomMul t.2 sp.2 (embedRawPoly blk.1 res.1),
         res.2.filterMap fun s ↦
           let cof := rawPolyMonom (rawMonomMul sp.2 (embedRawMonom blk.1 s.1.1)) (t.2 * s.1.2)
           if cof.isEmpty then none else some (cof, embedRawPoly blk.1 s.2)) := rfl

/-- Substage 2a on a single term `t = (μ, c)`: reduce modulo the (at most `d`) CPC blocks touched
by `μ`. -/
@[expose]
noncomputable def reduceTermAllCPC (D : Finset ℚ) (d : ℕ)
    (cpcBlks : List (List ℕ × List (List ℕ))) (t : RawTerm) : RawPoly × RawCert :=
  let touched := (cpcBlks.filter fun blk ↦ t.1.any fun v ↦ blk.1.any fun y ↦ y == v).take d
  touched.foldl
    (fun st blk ↦
      let mapped := st.1.map (reduceTermOneCPC D d blk)
      let nextP := (mapped.map Prod.fst).foldl rawPolyAdd []
      let nextC := st.2 ++ (mapped.map Prod.snd).flatten
      (nextP, nextC))
    ([t], [])

/-- Fold characterization of `reduceTermAllCPC`. -/
theorem reduceTermAllCPC_eq_foldl (D : Finset ℚ) (d : ℕ)
    (cpcBlks : List (List ℕ × List (List ℕ))) (t : RawTerm) :
    reduceTermAllCPC D d cpcBlks t =
      ((cpcBlks.filter fun blk ↦ t.1.any fun v ↦ blk.1.any fun y ↦ y == v).take d).foldl
        (fun st blk ↦
          let mapped := st.1.map (reduceTermOneCPC D d blk)
          ((mapped.map Prod.fst).foldl rawPolyAdd [], st.2 ++ (mapped.map Prod.snd).flatten))
        ([t], []) := rfl

/-- Substage 2a + 2b at a single degree level `deg`. -/
@[expose]
noncomputable def reduceOneLevel (D : Finset ℚ) (d : ℕ)
    (cpcBlks : List (List ℕ × List (List ℕ))) (quadG : List RawPoly)
    (st : RawPoly × RawPoly × RawCert) (deg : ℕ) : RawPoly × RawPoly × RawCert :=
  let cur := st.1; let remAcc := st.2.1; let certAcc := st.2.2
  let high := cur.filter fun t ↦ t.1.length == deg
  let low := cur.filter fun t ↦ decide (t.1.length < deg)
  let cpcMapped := high.map (reduceTermAllCPC D d cpcBlks)
  let mid := (cpcMapped.map Prod.fst).foldl rawPolyAdd low
  let cert1 := certAcc ++ (cpcMapped.map Prod.snd).flatten
  let high2 := mid.filter fun t ↦ t.1.length == deg
  let low2 := mid.filter fun t ↦ decide (t.1.length < deg)
  let qMapped : List (RawPoly × RawPoly × RawCert) := high2.map fun t ↦
    match quadG.find? (fun g ↦ (rawMonomDiv t.1 (g.headD ([], 0)).1).isSome) with
    | none => ([], [t], [])
    | some g =>
        let ν := (rawMonomDiv t.1 (g.headD ([], 0)).1).getD []
        let tailRed := rawPolyMonomMul (-t.2) ν g.tail
        let cof := rawPolyMonom ν t.2
        (tailRed, [], if cof.isEmpty then [] else [(cof, g)])
  let nextLow := (qMapped.map Prod.fst).foldl rawPolyAdd low2
  let nextRem := (qMapped.map fun x ↦ x.2.1).foldl rawPolyAdd remAcc
  let nextCert := cert1 ++ (qMapped.map fun x ↦ x.2.2).flatten
  (nextLow, nextRem, nextCert)

/-- On the all-empty state `([], [], [])`, `reduceOneLevel` returns `([], [], [])`. -/
theorem reduceOneLevel_empty (D : Finset ℚ) (d : ℕ)
    (cpcBlks : List (List ℕ × List (List ℕ))) (quadG : List RawPoly) (deg : ℕ) :
    reduceOneLevel D d cpcBlks quadG ([], [], []) deg = ([], [], []) := by
  simp [reduceOneLevel]

/-- **Two-stage raw polynomial-time membership certificate finder** for `IMP_d(Γ)` over a
dual-discriminator-closed language `Γ : Language D` (Corollary 1.4, `thm:corollary_dualdisc`). -/
@[expose]
noncomputable def dualDiscProveRaw (D : Finset ℚ) (d : ℕ) (tbl : LangProjTable)
    (inp : RawInstance × RawPoly) : Option RawCert :=
  let ri := inp.1; let rf := inp.2
  let n := ri.1; let m := D.card; let dl := domList D
  if rawHasEmptyRel tbl ri then
    if rf.isEmpty then some [] else some [(rf, [([], 1)])]
  else if n = 0 then
    if rf.isEmpty then some [] else none
  else if m = 0 then
    if rf.isEmpty then some [] else some [(rf, [([], 1)])]
  else
    let net := stabilizePC m tbl ri
    if netHasEmptyDom n m net then
      if rf.isEmpty then some [] else some [(rf, [([], 1)])]
    else
      let linTbl := buildLinSubTable dl n m net
      let s1Mapped := rf.map (elimLinTerm d linTbl)
      let cur0 := (s1Mapped.map Prod.fst).foldl rawPolyAdd []
      let cert0 := (s1Mapped.map Prod.snd).flatten
      let s2Cls := size2RawClasses n m net
      let s2DomG : List RawPoly := s2Cls.map fun e ↦
        let r := e.getLastD 0
        let sr := netDomIndices n m net r
        rawDomainPoly r [dl.getD (sr.getD 0 0) 0, dl.getD (sr.getD 1 0) 0]
      let s2Reps := s2Cls.map fun e ↦ [e.getLastD 0]
      let cpcCls := cpcRawClasses n m net
      let cpcBlks : List (List ℕ × List (List ℕ)) := cpcCls.map fun xi ↦
        let Y := (cpcColumnSplit n m net xi).2
        (Y, cpcIdxPts n m net xi Y)
      let cpcReps := cpcBlks.map Prod.fst
      let allReps := s2Reps ++ cpcReps
      let fanG : List RawPoly :=
        (List.range allReps.length).flatMap fun i ↦
          ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
            crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
      let quadG := s2DomG ++ fanG
      let fin := ((List.range (d + 1)).reverse).foldl
        (reduceOneLevel D d cpcBlks quadG) (cur0, [], cert0)
      if fin.2.1.isEmpty then some fin.2.2 else none

/-- Typed membership certificate finder for `IMPd Γ d` (Corollary 1.4, `thm:corollary_dualdisc`). -/
@[expose]
noncomputable def dualDiscProveMembership {D : Finset ℚ} (Γ : Language D) (d : ℕ)
    (inp : IMPdInput Γ d) : Option RawCert :=
  dualDiscProveRaw D d (langProjTable Γ) (instanceToRaw Γ inp.inst, mvPolyToRaw inp.poly)

end CertificateFinderDefs

/-! ### Common-denominator and `L¹`-norm bit-complexity bounds -/

section BoundedPolys

/-- A `RawPoly` `p` is `(n, deg, Δ, S)`-bounded if `RawPoly.WF n p`, every term has length `≤ deg`
and denominator dividing `Δ`, and the rational `L¹` norm `∑ |t.2|` is at most `S`. -/
@[expose]
def RawPolyBounded (n deg Δ : ℕ) (S : ℚ) (p : RawPoly) : Prop :=
  RawPoly.WF n p ∧ (∀ t ∈ p, t.1.length ≤ deg ∧ t.2.den ∣ Δ) ∧ (p.map fun t ↦ |t.2|).sum ≤ S

/-- Common denominators are preserved by rational addition. -/
theorem rat_add_den_dvd {q₁ q₂ : ℚ} {Δ : ℕ} (h₁ : q₁.den ∣ Δ) (h₂ : q₂.den ∣ Δ)
    (hΔ : 1 ≤ Δ) : (q₁ + q₂).den ∣ Δ := by
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  have hΔq : (Δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have heq : q₁ + q₂ = ((q₁.num * k₁ + q₂.num * k₂ : ℤ) : ℚ) / (Δ : ℚ) := by
    have hq1 : q₁ = ((q₁.num * k₁ : ℤ) : ℚ) / (Δ : ℚ) := by
      have hk1q : (k₁ : ℚ) ≠ 0 := fun h ↦ by
        obtain rfl : k₁ = 0 := Nat.cast_eq_zero.1 h; rw [mul_zero] at hk₁; omega
      rw [hk₁]; push_cast; rw [mul_div_mul_right _ _ hk1q, q₁.num_div_den]
    have hq2 : q₂ = ((q₂.num * k₂ : ℤ) : ℚ) / (Δ : ℚ) := by
      have hk2q : (k₂ : ℚ) ≠ 0 := fun h ↦ by
        obtain rfl : k₂ = 0 := Nat.cast_eq_zero.1 h; rw [mul_zero] at hk₂; omega
      rw [hk₂]; push_cast; rw [mul_div_mul_right _ _ hk2q, q₂.num_div_den]
    conv_lhs => rw [hq1, hq2]
    push_cast; ring
  have hmul : (q₁ + q₂).num * (Δ : ℤ) = ((q₁ + q₂).den : ℤ) * (q₁.num * k₁ + q₂.num * k₂) := by
    have hdq : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q₁ + q₂).den_nz
    have h1 : ((q₁ + q₂).num : ℚ) / (q₁ + q₂).den =
        ((q₁.num * k₁ + q₂.num * k₂ : ℤ) : ℚ) / (Δ : ℚ) := (q₁ + q₂).num_div_den.trans heq
    have hq : ((q₁ + q₂).num : ℚ) * Δ =
        ((q₁ + q₂).den : ℚ) * ((q₁.num * k₁ + q₂.num * k₂ : ℤ) : ℚ) := by
      have := (div_eq_div_iff hdq hΔq).1 h1; linarith
    exact_mod_cast hq
  have hdvd_n : (q₁ + q₂).den ∣ (q₁ + q₂).num.natAbs * Δ := by
    have hz := Int.natAbs_dvd_natAbs.2 (⟨_, hmul⟩ : ((q₁ + q₂).den : ℤ) ∣ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast (q₁ + q₂).den, Int.natAbs_natCast Δ] at hz
    exact hz
  exact (q₁ + q₂).reduced.symm.dvd_of_dvd_mul_left hdvd_n

/-- Common denominators multiply under rational multiplication. -/
theorem rat_mul_den_dvd {q₁ q₂ : ℚ} {Δ₁ Δ₂ : ℕ} (h₁ : q₁.den ∣ Δ₁) (h₂ : q₂.den ∣ Δ₂) :
    (q₁ * q₂).den ∣ Δ₁ * Δ₂ := by
  by_cases h0 : Δ₁ * Δ₂ = 0
  · rw [h0]; exact dvd_zero _
  obtain ⟨k₁, hk₁⟩ := h₁; obtain ⟨k₂, hk₂⟩ := h₂
  have hΔq : ((Δ₁ * Δ₂ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0
  have heq : q₁ * q₂ = ((q₁.num * q₂.num * (k₁ * k₂) : ℤ) : ℚ) / ((Δ₁ * Δ₂ : ℕ) : ℚ) := by
    have hk1q : (k₁ : ℚ) ≠ 0 := fun h ↦ h0 (by obtain rfl := Nat.cast_eq_zero.1 h; simp [hk₁])
    have hk2q : (k₂ : ℚ) ≠ 0 := fun h ↦ h0 (by obtain rfl := Nat.cast_eq_zero.1 h; simp [hk₂])
    have hq1 : q₁ = ((q₁.num * k₁ : ℤ) : ℚ) / (Δ₁ : ℚ) := by
      rw [hk₁]; push_cast; rw [mul_div_mul_right _ _ hk1q, q₁.num_div_den]
    have hq2 : q₂ = ((q₂.num * k₂ : ℤ) : ℚ) / (Δ₂ : ℚ) := by
      rw [hk₂]; push_cast; rw [mul_div_mul_right _ _ hk2q, q₂.num_div_den]
    conv_lhs => rw [hq1, hq2]
    rw [div_mul_div_comm]; congr 1 <;> push_cast <;> ring
  have hdq : ((q₁ * q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q₁ * q₂).den_nz
  have h1 : ((q₁ * q₂).num : ℚ) / (q₁ * q₂).den =
      ((q₁.num * q₂.num * (k₁ * k₂) : ℤ) : ℚ) / ((Δ₁ * Δ₂ : ℕ) : ℚ) :=
    (q₁ * q₂).num_div_den.trans heq
  have hmul : (q₁ * q₂).num * ((Δ₁ * Δ₂ : ℕ) : ℤ) =
      ((q₁ * q₂).den : ℤ) * (q₁.num * q₂.num * (k₁ * k₂)) := by
    have hq : ((q₁ * q₂).num : ℚ) * (Δ₁ * Δ₂ : ℕ) =
        ((q₁ * q₂).den : ℚ) * ((q₁.num * q₂.num * (k₁ * k₂) : ℤ) : ℚ) := by
      have := (div_eq_div_iff hdq hΔq).1 h1; linarith
    exact_mod_cast hq
  have hdvd_n : (q₁ * q₂).den ∣ (q₁ * q₂).num.natAbs * (Δ₁ * Δ₂) := by
    have hz := Int.natAbs_dvd_natAbs.2 (⟨_, hmul⟩ : ((q₁ * q₂).den : ℤ) ∣ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast (q₁ * q₂).den, Int.natAbs_natCast (Δ₁ * Δ₂)] at hz
    exact hz
  exact (q₁ * q₂).reduced.symm.dvd_of_dvd_mul_left hdvd_n

/-- `rawPolyAdd` preserves the common denominator `Δ` and adds the `L¹` bounds `S₁ + S₂`. -/
theorem rawPolyAdd_bounded {n deg Δ : ℕ} (hΔ : 1 ≤ Δ) {S₁ S₂ : ℚ} {p₁ p₂ : RawPoly}
    (h₁ : RawPolyBounded n deg Δ S₁ p₁) (h₂ : RawPolyBounded n deg Δ S₂ p₂) :
    RawPolyBounded n deg Δ (S₁ + S₂) (rawPolyAdd p₁ p₂) := by
  obtain ⟨hw1, hb1, hs1⟩ := h₁; obtain ⟨hw2, hb2, hs2⟩ := h₂
  obtain ⟨hw, hmv⟩ := rawPolyAdd_spec hw1 hw2
  have hcoeff : ∀ (p : RawPoly) (hp : RawPoly.WF n p) (t : RawTerm), t ∈ p →
      (rawToMvPoly n p).coeff (rawToMonom n t.1) = t.2 := fun p hp t ht ↦ by
    have hc := coeff_rawToMvPoly_of_wf hp (rawToMonom n t.1)
    rw [monomToRaw_rawToMonom (hp.1 t ht).1] at hc
    cases hf : p.find? (fun x ↦ decide (x.1 = t.1)) with
    | none => exact absurd (List.find?_eq_none.1 hf t ht) (by simp)
    | some x =>
      rw [hf] at hc
      have hxm := List.mem_of_find?_eq_some hf
      have hxe : x.1 = t.1 := by simpa using List.find?_some hf
      have hsame : x = t := by
        have hnd : (p.map Prod.fst).Nodup :=
          List.pairwise_map.2 (hp.2.imp fun h he ↦ by rw [he, rawMonomLt_irrefl] at h; cases h)
        clear hp hc hf hw hmv hb1 hb2 hs1 hs2 hw1 hw2
        induction p with
        | nil => cases ht
        | cons u us ih =>
          obtain ⟨hu, hus⟩ := List.nodup_cons.1 hnd
          rcases List.mem_cons.1 hxm with rfl | h1 <;> rcases List.mem_cons.1 ht with rfl | h2
          · rfl
          · exact absurd (hxe ▸ List.mem_map_of_mem (f := Prod.fst) h2) hu
          · exact absurd (hxe.symm ▸ List.mem_map_of_mem (f := Prod.fst) h1) hu
          · exact ih h2 h1 hus
      rwa [hsame] at hc
  have hcden : ∀ (p : RawPoly) (hp : RawPoly.WF n p),
      (∀ t ∈ p, t.1.length ≤ deg ∧ t.2.den ∣ Δ) → ∀ μ : RawMonom, RawMonom.WF n μ →
      ((rawToMvPoly n p).coeff (rawToMonom n μ)).den ∣ Δ ∧
      ((rawToMvPoly n p).coeff (rawToMonom n μ) ≠ 0 → μ.length ≤ deg) := by
    intro p hp hbp μ hμ
    have hc := coeff_rawToMvPoly_of_wf hp (rawToMonom n μ)
    rw [monomToRaw_rawToMonom hμ] at hc
    cases hf : p.find? (fun x ↦ decide (x.1 = μ)) with
    | none => rw [hf] at hc; rw [hc]; exact ⟨by simp, fun h ↦ absurd rfl h⟩
    | some x =>
      rw [hf] at hc; rw [hc]
      refine ⟨(hbp x (List.mem_of_find?_eq_some hf)).2, fun _ ↦ ?_⟩
      have hxe : x.1 = μ := by simpa using List.find?_some hf
      exact hxe ▸ (hbp x (List.mem_of_find?_eq_some hf)).1
  refine ⟨hw, fun t ht ↦ ?_, ?_⟩
  · have htw := (hw.1 t ht).1
    have hteq : t.2 = (rawToMvPoly n p₁).coeff (rawToMonom n t.1) +
        (rawToMvPoly n p₂).coeff (rawToMonom n t.1) := by
      rw [← hcoeff _ hw t ht, hmv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    obtain ⟨hd1, hl1⟩ := hcden p₁ hw1 hb1 t.1 htw
    obtain ⟨hd2, hl2⟩ := hcden p₂ hw2 hb2 t.1 htw
    have hlen : t.1.length ≤ deg := by
      by_cases hc1 : (rawToMvPoly n p₁).coeff (rawToMonom n t.1) = 0
      · exact hl2 fun hc2 ↦ (hw.1 t ht).2 (by rw [hteq, hc1, hc2, add_zero])
      · exact hl1 hc1
    exact ⟨hlen, hteq ▸ rat_add_den_dvd hd1 hd2 hΔ⟩
  · have hl1_eq : ∀ p : RawPoly, RawPoly.WF n p →
        (p.map fun t ↦ |t.2|).sum =
          ∑ α ∈ (rawToMvPoly n p).support, |(rawToMvPoly n p).coeff α| := by
      intro p hp
      classical
      have hnd : p.Nodup := hp.2.imp fun h he ↦ by rw [he, rawMonomLt_irrefl] at h; cases h
      have hinj : ∀ t₁ ∈ p, ∀ t₂ ∈ p, rawToMonom n t₁.1 = rawToMonom n t₂.1 → t₁ = t₂ := by
        intro t₁ h1 t₂ h2 he
        have hm : t₁.1 = t₂.1 := by
          rw [← monomToRaw_rawToMonom (hp.1 t₁ h1).1, he, monomToRaw_rawToMonom (hp.1 t₂ h2).1]
        have hc1 := hcoeff p hp t₁ h1; have hc2 := hcoeff p hp t₂ h2
        rw [he, hc2] at hc1; exact Prod.ext hm hc1.symm
      have hsup : (rawToMvPoly n p).support = p.toFinset.image (fun t ↦ rawToMonom n t.1) := by
        ext α; simp only [mem_support_iff, Finset.mem_image, List.mem_toFinset]
        refine ⟨fun hnz ↦ ?_, ?_⟩
        · have hc := coeff_rawToMvPoly_of_wf hp α
          cases hf : p.find? (fun x ↦ decide (x.1 = monomToRaw α)) with
          | none => rw [hf] at hc; exact absurd hc hnz
          | some x =>
            have hxe : x.1 = monomToRaw α := by simpa using List.find?_some hf
            exact ⟨x, List.mem_of_find?_eq_some hf, by rw [hxe, rawToMonom_monomToRaw α]⟩
        · rintro ⟨t, ht, rfl⟩; rw [hcoeff p hp t ht]; exact (hp.1 t ht).2
      rw [hsup, Finset.sum_image fun t₁ h1 t₂ h2 ↦
        hinj t₁ (List.mem_toFinset.1 h1) t₂ (List.mem_toFinset.1 h2)]
      calc (p.map fun t ↦ |t.2|).sum
          = ∑ t ∈ p.toFinset, |t.2| := (List.sum_toFinset _ hnd).symm
        _ = ∑ t ∈ p.toFinset, |(rawToMvPoly n p).coeff (rawToMonom n t.1)| :=
            Finset.sum_congr rfl fun t ht ↦ by rw [hcoeff p hp t (List.mem_toFinset.1 ht)]
    classical
    rw [hl1_eq _ hw, hmv]
    let U := (rawToMvPoly n p₁).support ∪ (rawToMvPoly n p₂).support
    calc ∑ α ∈ (rawToMvPoly n p₁ + rawToMvPoly n p₂).support,
            |(rawToMvPoly n p₁ + rawToMvPoly n p₂).coeff α|
        ≤ ∑ α ∈ U, |(rawToMvPoly n p₁).coeff α + (rawToMvPoly n p₂).coeff α| := by
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          exact Finset.sum_le_sum_of_subset_of_nonneg support_add fun _ _ _ ↦ abs_nonneg _
      _ ≤ ∑ α ∈ U, (|(rawToMvPoly n p₁).coeff α| + |(rawToMvPoly n p₂).coeff α|) :=
          Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
      _ = (∑ α ∈ U, |(rawToMvPoly n p₁).coeff α|) + (∑ α ∈ U, |(rawToMvPoly n p₂).coeff α|) :=
          Finset.sum_add_distrib
      _ = (p₁.map fun t ↦ |t.2|).sum + (p₂.map fun t ↦ |t.2|).sum := by
          rw [hl1_eq p₁ hw1, hl1_eq p₂ hw2]; congr 1
          · exact (Finset.sum_subset Finset.subset_union_left fun α _ h ↦ by
              simp [notMem_support_iff.1 h]).symm
          · exact (Finset.sum_subset Finset.subset_union_right fun α _ h ↦ by
              simp [notMem_support_iff.1 h]).symm
      _ ≤ S₁ + S₂ := add_le_add hs1 hs2

/-- Upper bound on `(enumMonomsUpTo n d).length`. -/
theorem length_enumMonomsUpTo_le_poly (n d : ℕ) :
    (enumMonomsUpTo n d).length ≤ (d + 1) * (n + 1) ^ d := by
  have hdeg : ∀ k, (enumMonomsDeg n k).length ≤ (n + 1) ^ k := fun k ↦ by
    induction k with
    | zero => simp [enumMonomsDeg_zero]
    | succ k ih =>
      rw [enumMonomsDeg_succ, nextMonomLevel_eq_flatMap]
      have hfl : ∀ ls : List ℕ,
          (ls.flatMap fun i ↦
            ((enumMonomsDeg n k).filter fun m ↦ m.all fun j ↦ decide (i ≤ j)).map (i :: ·)).length
            ≤ ls.length * (n + 1) ^ k := by
        intro ls; induction ls with
        | nil => simp
        | cons i is ihs =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [Nat.succ_mul, add_comm (is.length * (n + 1) ^ k)]
          exact Nat.add_le_add ((List.length_filter_le _ _).trans ih) ihs
      refine (hfl _).trans ?_
      rw [List.length_reverse, List.length_range, pow_succ, mul_comm ((n + 1) ^ k)]
      exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  rw [enumMonomsUpTo_eq_cons, List.length_cons]
  have hsum : ∀ j, j ≤ d → (enumMonomsPosUpTo n j).length ≤ j * (n + 1) ^ d := by
    intro j; induction j with
    | zero => intro _; simp [enumMonomsPosUpTo_zero]
    | succ j ih =>
      intro hj
      rw [enumMonomsPosUpTo_succ, List.length_append, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hj))
        ((hdeg (j + 1)).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hj))
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have hd := hsum d le_rfl
  linarith

/-- Encoded-length upper bound for any `(n, d, Δ, M)`-bounded `RawPoly`. -/
theorem length_encRawPoly_of_bounded {n d Δ : ℕ} (hΔ : 1 ≤ Δ) {M : ℕ} {p : RawPoly}
    (hp : RawPolyBounded n d Δ (M : ℚ) p) :
    (encRawPoly p).length ≤
      ((d + 1) * (n + 1) ^ d) *
        (4 * d * (2 * n + 1) + 4 * (Δ * M).size + 2 * Δ.size + 10) := by
  classical
  obtain ⟨hwf, hb, hs⟩ := hp
  have hplen : p.length ≤ (d + 1) * (n + 1) ^ d := by
    have hnd : (p.map Prod.fst).Nodup :=
      List.pairwise_map.2 (hwf.2.imp fun h he ↦ by rw [he, rawMonomLt_irrefl] at h; cases h)
    have hsub : (p.map Prod.fst).toFinset ⊆ (enumMonomsUpTo n d).toFinset := fun μ hμ ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hμ)
      exact List.mem_toFinset.2
        ((enumMonomsUpTo_spec n d).1 t.1 |>.2 ⟨(hwf.1 t ht).1, (hb t ht).1⟩)
    calc p.length = (p.map Prod.fst).toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd, List.length_map]
      _ ≤ (enumMonomsUpTo n d).length :=
          (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      _ ≤ (d + 1) * (n + 1) ^ d := length_enumMonomsUpTo_le_poly n d
  refine length_encRawPoly_of_bounds hplen fun t ht ↦
    ⟨(hwf.1 t ht).1, (hb t ht).1, ?_, Nat.le_of_dvd hΔ (hb t ht).2⟩
  have htle : |t.2| ≤ (M : ℚ) :=
    (List.single_le_sum (fun x hx ↦ by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
      |t.2| (List.mem_map_of_mem (f := fun s : RawTerm ↦ |s.2|) ht)).trans hs
  have hden_le : (t.2.den : ℚ) ≤ (Δ : ℚ) := by exact_mod_cast Nat.le_of_dvd hΔ (hb t ht).2
  have habs_eq : (t.2.num.natAbs : ℚ) = |t.2| * (t.2.den : ℚ) := by
    have hd : (t.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 t.2.den_nz
    have hnd : |t.2| = ((t.2.num.natAbs : ℕ) : ℚ) / (t.2.den : ℚ) := by
      conv_lhs => rw [← t.2.num_div_den]
      rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnd, div_mul_cancel₀ _ hd]
  have hq : (t.2.num.natAbs : ℚ) ≤ ((Δ * M : ℕ) : ℚ) := by
    rw [habs_eq, Nat.cast_mul, mul_comm (Δ : ℚ)]
    exact mul_le_mul htle hden_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast hq

/-- Bit-size subadditivity under multiplication: `(a * b).size ≤ a.size + b.size`. -/
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_le.2 (by
    rw [pow_add]
    exact Nat.mul_lt_mul'' a.lt_size_self b.lt_size_self)

/-- Bit-size bound under addition: `(a + b).size ≤ a.size + b.size + 1`. -/
theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 :=
  Nat.size_le.2 (by
    have ha : a < 2 ^ (a.size + b.size) := a.lt_size_self.trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
    have hb : b < 2 ^ (a.size + b.size) := b.lt_size_self.trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
    rw [pow_succ]; omega)

/-- Bit-size is bounded by the number itself: `a.size ≤ a`. -/
private theorem size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.2 Nat.lt_two_pow_self

/-- Polynomial-time fold of `rawPolyAdd` whenever all summands share a polynomial-bit common
denominator `Δ ≥ 1`, fixed degree `d`, polynomial variable bound `n`, and polynomial-bit `L¹`
bound. -/
theorem polytime_sumBoundedPolys (d : ℕ) {α : Type} {encA : α ↪ List Bool}
    {initFn : α → RawPoly} {listFn : α → List RawPoly}
    (hinit : ComputableInPolyTime initFn encA encRawPoly)
    (hlist : ComputableInPolyTime listFn encA (encList encRawPoly))
    (hbound : ∃ C k : ℕ, ∀ x : α,
      ∃ (n Δ M₀ M₁ : ℕ), 1 ≤ Δ ∧ n ≤ C * ((encA x).length + 1) ^ k ∧
        Δ.size ≤ C * ((encA x).length + 1) ^ k ∧
        M₀.size ≤ C * ((encA x).length + 1) ^ k ∧
        M₁.size ≤ C * ((encA x).length + 1) ^ k ∧
        RawPolyBounded n d Δ (M₀ : ℚ) (initFn x) ∧
        ∀ p ∈ listFn x, RawPolyBounded n d Δ (M₁ : ℚ) p) :
    ComputableInPolyTime (fun x ↦ (listFn x).foldl rawPolyAdd (initFn x))
      encA encRawPoly := by
  obtain ⟨Cb, kb, hbnd⟩ := hbound
  obtain ⟨pL, hpL_pb, hpL⟩ : ∃ pL : α → ℕ,
      PolyBounded (fun x : α ↦ (encA x).length) pL ∧
        ∀ x, (encList encRawPoly (listFn x)).length ≤ pL x :=
    ⟨_, hlist.polyBounded_length, fun _ ↦ le_rfl⟩
  let P : α → ℕ := fun x ↦ Cb * ((encA x).length + 1) ^ kb + pL x + 4
  have hP_pb : PolyBounded (fun x : α ↦ (encA x).length) P := by
    have hL : PolyBounded (fun x : α ↦ (encA x).length) (fun x : α ↦ (encA x).length) :=
      PolyBounded.self
    exact (((PolyBounded.const Cb).mul ((hL.add (.const 1)).pow kb)).add hpL_pb).add (.const 4)
  refine ComputableInPolyTime.foldl' hlist hinit polytime_rawPolyAdd
    (B := fun x ↦ ((d + 1) * (P x + 1) ^ d) *
      (4 * d * (2 * P x + 1) + 4 * (4 * P x) + 2 * P x + 10))
    ((((PolyBounded.const (d + 1)).mul ((hP_pb.add (.const 1)).pow d)).mul
      ((((((PolyBounded.const (4 * d)).mul (((PolyBounded.const 2).mul hP_pb).add (.const 1))).add
        ((PolyBounded.const 4).mul ((PolyBounded.const 4).mul hP_pb))).add
        ((PolyBounded.const 2).mul hP_pb)).add (.const 10)))))
    fun x i _ ↦ ?_
  obtain ⟨n, Δ, M₀, M₁, hΔ, hn, hlΔ, hlM0, hlM1, hbi, hbl⟩ := hbnd x
  set ls := (listFn x).take i
  have hfold_b : RawPolyBounded n d Δ ((M₀ + ls.length * M₁ : ℕ) : ℚ)
      (ls.foldl rawPolyAdd (initFn x)) := by
    have hsub : ∀ p ∈ ls, RawPolyBounded n d Δ (M₁ : ℚ) p :=
      fun p hp ↦ hbl p (List.mem_of_mem_take hp)
    clear hbl; revert hsub
    induction ls using List.reverseRecOn with
    | nil => intro _; simpa using hbi
    | append_singleton rs p ih =>
      intro hsub
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h3 := rawPolyAdd_bounded hΔ
        (ih fun q hq ↦ hsub q (List.mem_append_left _ hq)) (hsub p (by simp))
      refine ⟨h3.1, h3.2.1, h3.2.2.trans_eq ?_⟩
      rw [List.length_append, List.length_singleton]; push_cast; ring
  have hls_sz : ls.length.size ≤ pL x :=
    (size_le_self _).trans ((List.length_take_le' i _).trans
      ((SizedListEncoding.length_le (encA := encRawPoly) (encL := encList encRawPoly)
        (listFn x)).trans (hpL x)))
  have hsz_tot : (Δ * (M₀ + ls.length * M₁)).size ≤ 4 * P x := by
    have h1 := size_mul_le Δ (M₀ + ls.length * M₁)
    have h2 := size_add_le M₀ (ls.length * M₁)
    have h3 := size_mul_le ls.length M₁
    dsimp only [P]; omega
  have hΔP : Δ.size ≤ P x := hlΔ.trans (by dsimp [P]; omega)
  have hnP : n ≤ P x := hn.trans (by dsimp [P]; omega)
  have hdP : 4 * d * (2 * n + 1) ≤ 4 * d * (2 * P x + 1) := Nat.mul_le_mul_left _ (by omega)
  refine (length_encRawPoly_of_bounded hΔ hfold_b).trans ?_
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)) (by omega)

/-- Uniform constant denominator LCM `Δ_D ≥ 1` and magnitude bound `K_D ≥ 2` for all rationals
built from `D : Finset ℚ` in `buildLinSubTable`, `size2ClassRawGB`, and `crossTwoFanRawGB`. -/
theorem domain_rat_bounds (D : Finset ℚ) :
    ∃ Δ_D K_D : ℕ, 1 ≤ Δ_D ∧ 2 ≤ K_D ∧
      (∀ q : ℚ,
        q = 0 ∨ q = 1 ∨ q = -1 ∨ q ∈ D ∨
        (∃ a ∈ D, ∃ b ∈ D, q = -(a + b) ∨ q = a * b ∨ q = -a ∨ q = -(a * b)) ∨
        (∃ a₁ ∈ D, ∃ a₂ ∈ D, ∃ b₁ ∈ D, ∃ b₂ ∈ D, q = (a₂ - a₁) / (b₂ - b₁) ∨
          q = a₁ - ((a₂ - a₁) / (b₂ - b₁)) * b₁) →
        q.den ∣ Δ_D ∧ |q| ≤ (K_D : ℚ)) := by
  classical
  let base : List ℚ := (0 : ℚ) :: 1 :: (-1) :: D.toList
  let pairs : List ℚ := base.flatMap fun a ↦ base.flatMap fun b ↦
    [-(a + b), a * b, -a, -(a * b)]
  let quads : List ℚ := base.flatMap fun a1 ↦ base.flatMap fun a2 ↦
    base.flatMap fun b1 ↦ base.flatMap fun b2 ↦
      let α := (a2 - a1) / (b2 - b1)
      [α, a1 - α * b1]
  let all := base ++ pairs ++ quads
  let Δ_D : ℕ := all.foldl (fun acc q ↦ Nat.lcm acc q.den) 1
  let K_D : ℕ := all.foldl (fun acc q ↦ max acc (q.num.natAbs + 1)) 2
  have hΔ : 1 ≤ Δ_D ∧ ∀ q ∈ all, q.den ∣ Δ_D := by
    have haux : ∀ (ls : List ℚ) (a : ℕ), 1 ≤ a →
        let r := ls.foldl (fun acc q ↦ Nat.lcm acc q.den) a
        1 ≤ r ∧ a ∣ r ∧ ∀ q ∈ ls, q.den ∣ r := by
      intro ls; induction ls with
      | nil => intro a ha; exact ⟨ha, dvd_refl a, by simp⟩
      | cons q qs ih =>
        intro a ha
        obtain ⟨h1, hd, hall⟩ :=
          ih _ (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ha) q.den_nz))
        refine ⟨h1, (Nat.dvd_lcm_left _ _).trans hd, fun x hx ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hm
        · exact (Nat.dvd_lcm_right _ _).trans hd
        · exact hall x hm
    obtain ⟨h1, _, h2⟩ := haux all 1 le_rfl; exact ⟨h1, h2⟩
  have hK : 2 ≤ K_D ∧ ∀ q ∈ all, |q| ≤ (K_D : ℚ) := by
    have haux : ∀ (ls : List ℚ) (a : ℕ),
        a ≤ ls.foldl (fun acc q ↦ max acc (q.num.natAbs + 1)) a ∧
        ∀ q ∈ ls, q.num.natAbs + 1 ≤ ls.foldl (fun acc q ↦ max acc (q.num.natAbs + 1)) a := by
      intro ls; induction ls with
      | nil => intro a; exact ⟨le_rfl, by simp⟩
      | cons q qs ih =>
        intro a; obtain ⟨h1, h2⟩ := ih (max a (q.num.natAbs + 1))
        refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hm
        · exact (le_max_right _ _).trans h1
        · exact h2 x hm
    obtain ⟨h1, h2⟩ := haux all 2
    refine ⟨h1, fun q hq ↦ ?_⟩
    calc |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
          conv_lhs => rw [← q.num_div_den]
          rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      _ ≤ (q.num.natAbs : ℚ) :=
          div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)
      _ ≤ (K_D : ℚ) := by exact_mod_cast (Nat.le_succ _).trans (h2 q hq)
  refine ⟨Δ_D, K_D, hΔ.1, hK.1, fun q hq ↦ ?_⟩
  have hin_base : ∀ x ∈ D, x ∈ base := fun x hx ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (Finset.mem_toList.2 hx)))
  have hmem : q ∈ all := by
    rcases hq with rfl | rfl | rfl | hd | ⟨a, ha, b, hb, hp⟩ |
      ⟨a1, ha1, a2, ha2, b1, hb1, b2, hb2, h4⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (by simp [base]))
    · exact List.mem_append_left _ (List.mem_append_left _ (by simp [base]))
    · exact List.mem_append_left _ (List.mem_append_left _ (by simp [base]))
    · exact List.mem_append_left _ (List.mem_append_left _ (hin_base q hd))
    · refine List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨a, hin_base a ha, List.mem_flatMap.2 ⟨b, hin_base b hb, ?_⟩⟩))
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨a1, hin_base a1 ha1,
        List.mem_flatMap.2 ⟨a2, hin_base a2 ha2, List.mem_flatMap.2 ⟨b1, hin_base b1 hb1,
          List.mem_flatMap.2 ⟨b2, hin_base b2 hb2, ?_⟩⟩⟩⟩)
      rcases h4 with rfl | rfl <;> simp
  exact ⟨hΔ.2 q hmem, hK.2 q hmem⟩

/-- Extract a polynomial-bit common denominator `Δ₀ ≥ 1` and `L¹` bound `M₀` from any `rf`. -/
theorem rawPoly_input_denom_l1 (rf : RawPoly) :
    ∃ Δ₀ M₀ : ℕ, 1 ≤ Δ₀ ∧
      Δ₀.size ≤ 2 * (encRawPoly rf).length + 2 ∧
      M₀.size ≤ 2 * (encRawPoly rf).length + 2 ∧
      (∀ t ∈ rf, t.2.den ∣ Δ₀ ∧ |t.2| ≤ (M₀ : ℚ)) ∧
      (rf.map fun t ↦ |t.2|).sum ≤ (M₀ : ℚ) := by
  let Δ₀ := rf.foldl (fun acc t ↦ acc * t.2.den) 1
  let M₀ := rf.foldl (fun acc t ↦ acc + t.2.num.natAbs) 0
  have hrat_bounds : ∀ q : ℚ, q.num.natAbs < 2 ^ (encRat q).length ∧
      q.den < 2 ^ (encRat q).length := fun q ↦
    ⟨natAbs_num_lt_two_pow_length_encRat q, den_lt_two_pow_length_encRat q⟩
  have hprod : ∀ ls : RawPoly,
      1 ≤ ls.foldl (fun acc t ↦ acc * t.2.den) 1 ∧
      (∀ t ∈ ls, t.2.den ∣ ls.foldl (fun acc t ↦ acc * t.2.den) 1) ∧
      ls.foldl (fun acc t ↦ acc * t.2.den) 1 < 2 ^ ((encRawPoly ls).length + 1) := by
    intro ls; induction ls using List.reverseRecOn with
    | nil => exact ⟨le_rfl, by simp, by simp⟩
    | append_singleton rs t ih =>
      obtain ⟨h1, hd, hlt⟩ := ih
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hden_lt : t.2.den < 2 ^ (encRawTerm t).length :=
        (hrat_bounds t.2).2.trans_le (Nat.pow_le_pow_right (by omega)
          (by change (encRat t.2).length ≤ (encPair encRawMonom encRat t).length
              rw [length_encPair]; omega))
      have henc : (encRawPoly rs).length + 1 + (encRawTerm t).length ≤
          (encRawPoly (rs ++ [t])).length + 1 :=
        length_encRawPoly_append_singleton rs t
      refine ⟨Nat.mul_pos h1 t.2.den_pos, fun s hs ↦ ?_,
        (Nat.mul_lt_mul'' hlt hden_lt).trans_le
          (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) henc)⟩
      rcases List.mem_append.1 hs with hm | hm
      · exact (hd s hm).trans (Nat.dvd_mul_right _ _)
      · rw [List.mem_singleton.1 hm]; exact Nat.dvd_mul_left _ _
  have hsum : ∀ ls : RawPoly, (∀ t ∈ ls, t ∈ rf) →
      ls.foldl (fun acc t ↦ acc + t.2.num.natAbs) 0 ≤
        ls.length * 2 ^ (encRawPoly rf).length ∧
      (ls.map fun t ↦ |t.2|).sum ≤
        ((ls.foldl (fun acc t ↦ acc + t.2.num.natAbs) 0 : ℕ) : ℚ) := by
    intro ls; induction ls using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton rs t ih =>
      intro hls
      obtain ⟨hle, hq⟩ := ih fun u hu ↦ hls u (List.mem_append_left _ hu)
      have htl : (encRat t.2).length ≤ (encRawPoly rf).length :=
        (by change (encRat t.2).length ≤ (encPair encRawMonom encRat t).length
            rw [length_encPair]; omega : (encRat t.2).length ≤ (encRawTerm t).length).trans
          (SizedListEncoding.length_elem_le rf t (hls t (by simp)))
      have htn : t.2.num.natAbs ≤ 2 ^ (encRawPoly rf).length :=
        (hrat_bounds t.2).1.le.trans (Nat.pow_le_pow_right (by omega) htl)
      have htabs : |t.2| ≤ (t.2.num.natAbs : ℚ) := by
        calc |t.2| = (t.2.num.natAbs : ℚ) / (t.2.den : ℚ) := by
              conv_lhs => rw [← t.2.num_div_den]
              rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          _ ≤ (t.2.num.natAbs : ℚ) :=
              div_le_self (Nat.cast_nonneg _) (by exact_mod_cast t.2.den_pos)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton, Nat.add_mul, Nat.one_mul, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      refine ⟨Nat.add_le_add hle htn, ?_⟩
      rw [Nat.cast_add]; linarith
  obtain ⟨hΔ1, hΔd, hΔlt⟩ := hprod rf
  obtain ⟨hMle, hMs⟩ := hsum rf fun _ h ↦ h
  have hMsz : M₀.size ≤ 2 * (encRawPoly rf).length + 2 := Nat.size_le.2 (by
    have hrl : rf.length < 2 ^ ((encRawPoly rf).length + 1) :=
      lt_of_le_of_lt (SizedListEncoding.length_le (encA := encRawTerm) (encL := encRawPoly) rf)
        (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
    calc M₀ ≤ rf.length * 2 ^ (encRawPoly rf).length := hMle
      _ < 2 ^ ((encRawPoly rf).length + 1) * 2 ^ (encRawPoly rf).length :=
          Nat.mul_lt_mul_of_pos_right hrl (by positivity)
      _ ≤ 2 ^ (2 * (encRawPoly rf).length + 2) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨Δ₀, M₀, hΔ1, (Nat.size_le.2 hΔlt).trans (by omega), hMsz,
    fun t ht ↦ ⟨hΔd t ht,
      (List.single_le_sum
        (fun x hx ↦ by
          obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
          exact abs_nonneg _)
        |t.2| (List.mem_map_of_mem (f := fun s : RawTerm ↦ |s.2|) ht)).trans hMs⟩,
    hMs⟩

/-- `RawPolyBounded` is preserved by `rawPolyMonomMul q ν p`. -/
theorem rawPolyMonomMul_bounded {n d₁ d₂ Δ₁ Δ₂ : ℕ} {K S : ℚ} (hK : 0 ≤ K)
    {q : ℚ} {ν : RawMonom} {p : RawPoly}
    (hqd : q.den ∣ Δ₁) (hqa : |q| ≤ K) (hνw : RawMonom.WF n ν) (hνl : ν.length ≤ d₁)
    (hp : RawPolyBounded n d₂ Δ₂ S p) :
    RawPolyBounded n (d₁ + d₂) (Δ₁ * Δ₂) (K * S) (rawPolyMonomMul q ν p) := by
  obtain ⟨hpw, hpb, hps⟩ := hp
  obtain ⟨hw, _⟩ := rawPolyMonomMul_spec q hνw hpw
  by_cases hq0 : q = 0
  · rw [hq0, rawPolyMonomMul_zero]
    exact ⟨⟨by simp, .nil⟩, by simp, mul_nonneg hK ((List.sum_nonneg fun x hx ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _).trans hps)⟩
  · refine ⟨hw, fun t ht ↦ ?_, ?_⟩
    · rw [rawPolyMonomMul_of_ne hq0, List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      have hlen := (rawMonomMul_spec hνw (hpw.1 s hs).1).2.1
      have hsb := (hpb s hs).1
      dsimp only
      exact ⟨by omega, rat_mul_den_dvd hqd (hpb s hs).2⟩
    · simp only [rawPolyMonomMul_of_ne hq0, List.map_map, Function.comp_def, abs_mul]
      have hpull : ∀ ls : RawPoly, (ls.map fun s ↦ |q| * |s.2|).sum =
          |q| * (ls.map fun s ↦ |s.2|).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons s ss ih => simp [ih, mul_add]
      rw [hpull]
      exact mul_le_mul hqa hps (List.sum_nonneg fun x hx ↦ by
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _) hK

end BoundedPolys

end Papers.arxiv_2410_22102
