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

public import Papers.arxiv_2410_22102.DualDiscriminatorPC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Discriminator: Polynomial-Time `degLex` Gröbner Basis (Sections 4.1–4.3, Theorem 1.3)

This module proves Lemma 4.3 (`lem:GB of I_CPC_i`), Definition 4.4 (`def:DFL`), Lemma 4.5
(`lem:red GB of D union F`), Algorithm 3 (`alg:CalculatingGB`), Theorem 4.6
(`thm:majority_maintheorem`), and Headline Theorem 1.3 (`thm:main_dualdisc`) of Arpitha P.
Bharathi and Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual
Discriminator* (`arXiv:2410.22102`), for an arbitrary finite domain `D : Finset ℚ` and any
constraint language `Γ : Language D` closed under the dual discriminator polymorphism `∇`, under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_22102.fglmRaw`: executable rational Gaussian-elimination FGLM solver
  computing the exact reduced monic `degLex` Gröbner basis (of degree `≤ |R_i|`) and standard
  monomial basis of a nonempty finite point set `R_i ⊆ ℚ^r`.
* `Papers.arxiv_2410_22102.cpcClassGB`: the reduced monic `degLex` Gröbner basis
  `𝒢_i = G_i ∪ S_i` of the `i`-th chained permutation constraint ideal `I_{CPC_i}`.
* `Papers.arxiv_2410_22102.setD`, `Papers.arxiv_2410_22102.setF`,
  `Papers.arxiv_2410_22102.setL`: Definition 4.4 (`def:DFL`, `main.tex:981–989`) families of
  partial domain polynomials, two-fan quadratics, and size-2 bijection lines.
* `Papers.arxiv_2410_22102.dualDiscGB`: Algorithm 3 (`alg:CalculatingGB`, `main.tex:1028–1084`)
  computing a `degLex` Gröbner basis of `C.combinatorialIdeal` of degree `≤ D.card.factorial` in
  polynomial time in `C.numVars`.

## Main results

* `Papers.arxiv_2410_22102.lem_GB_of_I_CPC` (Lemma 4.3, `lem:GB of I_CPC_i`, `main.tex:895–921`):
  for every `CPC_i`, `𝒢_i = G_i ∪ S_i` is the reduced monic `degLex` Gröbner basis of `I_{CPC_i}`
  (every polynomial having total degree `≤ D.card ≤ D.card.factorial`), `⋃_i 𝒢_i` is the reduced
  monic `degLex` Gröbner basis of `∑_i I_{CPC_i}`, and `⋃_i 𝒢_i` is computable in polynomial time.
* `Papers.arxiv_2410_22102.lem_red_GB_of_D_union_F` (Lemma 4.5, `lem:red GB of D union F`,
  `main.tex:998–1000`): for any language `Γ` of complete and two-fan binary relations over `D`,
  `dualDiscGB` computes the unique reduced monic `degLex` Gröbner basis `𝒢_CF` of `I_CF` in
  polynomial time, and `𝒢_CF ⊆ setD D n ∪ setF D n ∪ setL D n`.
* `Papers.arxiv_2410_22102.thm_majority_maintheorem` (Theorem 4.6, `thm:majority_maintheorem`,
  `main.tex:1089–1092`) & `Papers.arxiv_2410_22102.thm_main_dualdisc` (Theorem 1.3,
  `thm:main_dualdisc`, `main.tex:120–123`): for every finite domain `D : Finset ℚ` and
  dual-discriminator-closed language `Γ : Language D`, `dualDiscGB hΓ` computes a `degLex` Gröbner
  basis of `C.combinatorialIdeal` of maximum total degree `≤ D.card.factorial` in deterministic
  multi-tape Turing machine polynomial time (both `ComputableInPolyTime` and explicit
  `C_Γ * (C.numVars + 1) ^ k_Γ` time and space).

## References

* Arpitha P. Bharathi, Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual
  Discriminator*, `arXiv:2410.22102`, Sections 1 and 4.1–4.3.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.Polymorphism PaperLib.MonomialOrder
open scoped _root_.MonomialOrder

/-! ### Bounded-input constant-time lookup and executable rational FGLM Gröbner solver -/

section BoundedFGLM

/-- Any function `f : α → β` is computable in polynomial time on the domain of inputs whose
encoded length is bounded by a fixed constant `K : ℕ` (via a fixed finite association table). -/
noncomputable def boundedEncLookup {α β : Type} (encA : α ↪ List Bool) (f : α → β) (dflt : β)
    (K : ℕ) : List Bool → β := by
  classical
  let words : Finset (List Bool) :=
    (Finset.range (K + 1)).biUnion fun len ↦
      (Finset.univ : Finset (Fin len → Bool)).image List.ofFn
  let tbl : List (List Bool × β) :=
    words.toList.filterMap fun w ↦
      if h : ∃ a : α, encA a = w then some (w, f h.choose) else none
  exact fun w ↦ ((tbl.find? fun kv ↦ decide (kv.1 = w)).map Prod.snd).getD dflt

/-- `boundedEncLookup encA f dflt K` runs in constant/linear polynomial time and agrees identically
with `f a` on every input `a : α` satisfying `(encA a).length ≤ K`. -/
theorem boundedEncLookup_spec {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → β) (dflt : β) (K : ℕ) :
    ComputableInPolyTime (boundedEncLookup encA f dflt K) encBits encB ∧
      ∀ a : α, (encA a).length ≤ K → boundedEncLookup encA f dflt K (encA a) = f a := by
  classical
  let words : Finset (List Bool) :=
    (Finset.range (K + 1)).biUnion fun len ↦
      (Finset.univ : Finset (Fin len → Bool)).image List.ofFn
  let tbl : List (List Bool × β) :=
    words.toList.filterMap fun w ↦
      if h : ∃ a : α, encA a = w then some (w, f h.choose) else none
  have heq : boundedEncLookup encA f dflt K =
      fun w ↦ ((tbl.find? fun kv ↦ decide (kv.1 = w)).map Prod.snd).getD dflt := rfl
  rw [heq]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · let encKV := encPair encBits encB
    have hf := ComputableInPolyTime.findWith
      ((ComputableInPolyTime.snd encBits encKV).fst'.decide_eq'
        (ComputableInPolyTime.fst encBits encKV))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.const tbl)
    exact ((hf.optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encKV) ([], dflt))).snd').of_enc_eq
      fun w ↦ congrArg encB (by cases tbl.find? _ <;> rfl)
  · have hw : encA a ∈ words := Finset.mem_biUnion.2
      ⟨(encA a).length, Finset.mem_range.2 (Nat.lt_succ_of_le ha),
        Finset.mem_image.2 ⟨(encA a).get, Finset.mem_univ _, List.ofFn_get (encA a)⟩⟩
    have hex : ∃ x : α, encA x = encA a := ⟨a, rfl⟩
    have hmem : (encA a, f a) ∈ tbl := by
      refine List.mem_filterMap.2 ⟨encA a, Finset.mem_toList.2 hw, ?_⟩
      rw [dite_eq_left hex, show hex.choose = a from encA.injective hex.choose_spec]
    cases hfind : tbl.find? (fun kv ↦ decide (kv.1 = encA a)) with
    | none =>
      have := List.find?_eq_none.1 hfind _ hmem; simp at this
    | some kv =>
      have hkvm := List.mem_of_find?_eq_some hfind
      have hkveq : kv.1 = encA a := of_decide_eq_true
        (List.find?_some (p := fun s : List Bool × β ↦ decide (s.1 = encA a)) hfind)
      obtain ⟨w, _, hw_eq⟩ := List.mem_filterMap.1 hkvm
      by_cases hx : ∃ x : α, encA x = w
      · rw [dite_eq_left hx] at hw_eq
        cases hw_eq
        dsimp at hkveq ⊢
        rw [hfind, Option.map_some, Option.getD_some,
          show hx.choose = a from encA.injective (hx.choose_spec.trans hkveq)]
      · rw [dite_eq_right hx] at hw_eq; cases hw_eq

/-- Evaluate a `RawMonom` on a rational point `pt : List ℚ`. -/
@[expose]
def evalRawMonom (pt : List ℚ) (μ : RawMonom) : ℚ :=
  (μ.map fun i ↦ pt.getD i 0).prod

/-- An echelon row `(pivotIdx, evalVec, basisMonom, rowPoly)` in executable rational FGLM. -/
abbrev FGLMRow : Type := ℕ × List ℚ × RawMonom × RawPoly

/-- Forward triangular reduction of `(v, p)` against existing FGLM echelon rows. -/
@[expose]
def fglmReduce (rows : List FGLMRow) (v : List ℚ) (p : RawPoly) : List ℚ × RawPoly :=
  rows.foldl
    (fun vp row ↦
      let c := vp.1.getD row.1 0
      (List.zipWith (fun a b ↦ a - c * b) vp.1 row.2.1,
       rawPolySub vp.2 (rawPolySmul c row.2.2.2)))
    (v, p)

/-- First index `k < v.length` where `v[k] ≠ 0`, or `none` if `v` is all zeros. -/
@[expose]
def firstNonzeroRat (v : List ℚ) : Option ℕ :=
  (List.range v.length).find? fun k ↦ decide (v.getD k 0 ≠ 0)

/-- Single FGLM step processing a candidate monomial `μ` in increasing `degLex` order. -/
@[expose]
def fglmStep (pts : List (List ℚ)) (st : List RawPoly × List FGLMRow) (μ : RawMonom) :
    List RawPoly × List FGLMRow :=
  let G := st.1
  let rows := st.2
  if G.any (fun g ↦ (rawMonomDiv μ (g.headD ([], 0)).1).isSome) then
    st
  else
    let v₀ := pts.map fun pt ↦ evalRawMonom pt μ
    let vp := fglmReduce rows v₀ [(μ, 1)]
    match firstNonzeroRat vp.1 with
    | none => (G ++ [vp.2], rows)
    | some piv =>
        let inv := (vp.1.getD piv 1)⁻¹
        (G, rows ++ [(piv, vp.1.map (inv * ·), μ, rawPolySmul inv vp.2)])

/-- Conditional characterization of `fglmStep`. -/
theorem fglmStep_eq_ite (pts : List (List ℚ)) (st : List RawPoly × List FGLMRow) (μ : RawMonom) :
    fglmStep pts st μ =
      if st.1.any (fun g ↦ (rawMonomDiv μ (g.headD ([], 0)).1).isSome) then st
      else
        let vp := fglmReduce st.2 (pts.map fun pt ↦ evalRawMonom pt μ) [(μ, 1)]
        match firstNonzeroRat vp.1 with
        | none => (st.1 ++ [vp.2], st.2)
        | some piv =>
            let inv := (vp.1.getD piv 1)⁻¹
            (st.1, st.2 ++ [(piv, vp.1.map (inv * ·), μ, rawPolySmul inv vp.2)]) := rfl

/-- Full executable rational FGLM algorithm on `r` variables and finite point list `pts`, returning
`(G, B)` where `G` is the exact reduced monic `degLex` Gröbner basis of `I(pts)` (every `g ∈ G`
having total degree `≤ pts.length`) and `B` is the list of `degLex`-standard monomials. -/
@[expose]
def fglmRun (r : ℕ) (pts : List (List ℚ)) : List RawPoly × List RawMonom :=
  let res := (enumMonomsUpTo r pts.length).foldl (fglmStep pts) ([], [])
  (res.1, res.2.map fun row ↦ row.2.2.1)

/-- Fold characterization of `fglmRun`. -/
theorem fglmRun_eq_foldl (r : ℕ) (pts : List (List ℚ)) :
    fglmRun r pts =
      let res := (enumMonomsUpTo r pts.length).foldl (fglmStep pts) ([], [])
      (res.1, res.2.map fun row ↦ row.2.2.1) := rfl

/-- The reduced monic `degLex` Gröbner basis returned by `fglmRun r pts`. -/
@[expose]
def fglmRaw (r : ℕ) (pts : List (List ℚ)) : List RawPoly :=
  (fglmRun r pts).1

/-- Convert a rational list `pt : List ℚ` to a point `Fin r → ℚ`. -/
@[expose]
def listToPoint (r : ℕ) (pt : List ℚ) : Fin r → ℚ :=
  fun i ↦ pt.getD i.1 0

/-- Coordinate evaluation of `listToPoint`. -/
theorem listToPoint_apply (r : ℕ) (pt : List ℚ) (i : Fin r) :
    listToPoint r pt i = pt.getD i.1 0 := rfl

private theorem eval_rawMonom_eq (r : ℕ) (pt : List ℚ) {μ : RawMonom} (hμ : RawMonom.WF r μ) :
    eval (listToPoint r pt) (monomial (rawToMonom r μ) (1 : ℚ)) = evalRawMonom pt μ := by
  have hall : ∀ x ∈ μ, x < r := hμ.2
  clear hμ
  induction μ with
  | nil => simp [rawToMonom_nil, evalRawMonom]
  | cons a as ih =>
    have ha : a < r := hall a List.mem_cons_self
    have has : ∀ x ∈ as, x < r := fun x hx ↦ hall x (List.mem_cons_of_mem a hx)
    rw [rawToMonom_cons_of_lt ha as,
      show monomial (Finsupp.single ⟨a, ha⟩ 1 + rawToMonom r as) (1 : ℚ) =
        X ⟨a, ha⟩ * monomial (rawToMonom r as) 1 by
          rw [X, monomial_mul_monomial, mul_one],
      map_mul, eval_X, ih has]
    simp [evalRawMonom, listToPoint]

/-- **Complete algebraic correctness of executable rational FGLM (`fglmRun r pts`)**:
for any nonempty finite list `pts : List (List ℚ)` (`s = pts.length ≥ 1`):
1. `G` is the exact reduced monic `degLex` Gröbner basis of `vanishingIdeal ℚ S` where
   `S = {listToPoint r pt | pt ∈ pts}`;
2. Every `g ∈ G` satisfies `RawPoly.WF r g`, is monic `(q, 1) :: tail` with `q.length ≤ s`, and
   has tail
   supported strictly on `B`;
3. `B` contains `[]` (`1`), has `B.length ≤ s`, is linearly independent on `S`, and equals the
   exact set of monomials in `Fin r →₀ ℕ` not divisible by any `LM(g)` (`g ∈ G`). -/
theorem fglmRun_spec (r : ℕ) {pts : List (List ℚ)} (hpts_ne : pts ≠ []) :
    _root_.MonomialOrder.degLex.IsReducedGroebnerBasis
      ((((fglmRun r pts).1.map (rawToMvPoly r)).toFinset : Finset (MvPolynomial (Fin r) ℚ)) :
        Set (MvPolynomial (Fin r) ℚ))
      (vanishingIdeal ℚ {x : Fin r → ℚ | ∃ pt ∈ pts, listToPoint r pt = x}) ∧
    (∀ g ∈ (fglmRun r pts).1, RawPoly.WF r g ∧
      ∃ q tail, g = (q, 1) :: tail ∧ 1 ≤ q.length ∧ q.length ≤ pts.length ∧
      rawToMvPoly r g ∈
        vanishingIdeal ℚ {x : Fin r → ℚ | ∃ pt ∈ pts, listToPoint r pt = x} ∧
      ∀ t ∈ tail, t.1 ∈ (fglmRun r pts).2 ∧ rawMonomLt t.1 q = true) ∧
    [] ∈ (fglmRun r pts).2 ∧ (fglmRun r pts).2.length ≤ pts.length ∧
    (∀ b ∈ (fglmRun r pts).2, RawMonom.WF r b ∧ b.length ≤ pts.length) ∧
    (∀ μ : RawMonom, RawMonom.WF r μ →
      (μ ∈ (fglmRun r pts).2 ↔
        ∀ g ∈ (fglmRun r pts).1, ¬ rawToMonom r (g.headD ([], 0)).1 ≤ rawToMonom r μ)) ∧
    (∀ P : MvPolynomial (Fin r) ℚ,
      (∀ α ∈ P.support, monomToRaw α ∈ (fglmRun r pts).2) →
      (∀ x ∈ ({x : Fin r → ℚ | ∃ pt ∈ pts, listToPoint r pt = x} : Set (Fin r → ℚ)),
        eval x P = 0) → P = 0) := by
  set s := pts.length
  have hs_pos : 0 < s := List.length_pos_iff.2 hpts_ne
  set S : Set (Fin r → ℚ) := {x | ∃ pt ∈ pts, listToPoint r pt = x}
  set monoms := enumMonomsUpTo r s
  obtain ⟨hmon_mem, hmon_pw, _⟩ := enumMonomsUpTo_spec r s
  have hred_spec : ∀ (rows : List FGLMRow) (B : List RawMonom),
      (∀ row ∈ rows, row.1 < s ∧ row.2.1.length = s ∧ row.2.1.getD row.1 0 = 1 ∧
        (∀ j < s, row.2.1.getD j 0 =
          eval (listToPoint r (pts.getD j [])) (rawToMvPoly r row.2.2.2)) ∧
        RawPoly.WF r row.2.2.2 ∧ (∀ t ∈ row.2.2.2, t.1 ∈ B)) →
      rows.Pairwise (fun r₁ r₂ ↦ r₂.2.1.getD r₁.1 0 = 0) →
      ∀ (v : List ℚ) (p : RawPoly),
        v.length = s → RawPoly.WF r p →
        (∀ j < s, v.getD j 0 = eval (listToPoint r (pts.getD j [])) (rawToMvPoly r p)) →
        let vp := fglmReduce rows v p
        vp.1.length = s ∧ RawPoly.WF r vp.2 ∧
        (∀ j < s, vp.1.getD j 0 = eval (listToPoint r (pts.getD j [])) (rawToMvPoly r vp.2)) ∧
        (∀ row ∈ rows, vp.1.getD row.1 0 = 0) ∧
        (∀ α ∈ (rawToMvPoly r vp.2 - rawToMvPoly r p).support, monomToRaw α ∈ B) := by
    intro rows B hrows hpw
    induction rows with
    | nil =>
      intro v p hvl hpw' hev
      exact ⟨hvl, hpw', hev, by simp, by simp [fglmReduce]⟩
    | cons row rs ih =>
      intro v p hvl hpw' hev
      obtain ⟨hpiv_lt, hrlen, hr1, hrev, hrwf, hrB⟩ := hrows row List.mem_cons_self
      obtain ⟨hzero_rs, hpw_rs⟩ := List.pairwise_cons.1 hpw
      set c := v.getD row.1 0
      set v₁ := List.zipWith (fun a b ↦ a - c * b) v row.2.1
      set p₁ := rawPolySub p (rawPolySmul c row.2.2.2)
      have hv₁_len : v₁.length = s := by simp [v₁, hvl, hrlen]
      obtain ⟨hsm_wf, hsm_mv⟩ := rawPolySmul_spec c hrwf
      obtain ⟨hp₁_wf, hp₁_mv⟩ := rawPolySub_spec hpw' hsm_wf
      have hv₁_get : ∀ j < s, v₁.getD j 0 = v.getD j 0 - c * row.2.1.getD j 0 := fun j hj ↦ by
        simp [v₁, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
          List.getElem?_eq_getElem (hvl ▸ hj), List.getElem?_eq_getElem (hrlen ▸ hj)]
      have hv₁_ev : ∀ j < s,
          v₁.getD j 0 = eval (listToPoint r (pts.getD j [])) (rawToMvPoly r p₁) := fun j hj ↦ by
        rw [hv₁_get j hj, hev j hj, hrev j hj, hp₁_mv, hsm_mv, map_sub, map_mul, eval_C]
      have hv₁_piv : v₁.getD row.1 0 = 0 := by rw [hv₁_get row.1 hpiv_lt, hr1, mul_one, sub_self]
      obtain ⟨hl2, hwf2, hev2, hz2, hdiff2⟩ :=
        ih (fun x hx ↦ hrows x (List.mem_cons_of_mem row hx)) hpw_rs v₁ p₁ hv₁_len hp₁_wf hv₁_ev
      have hpiv_still : ∀ (ls : List FGLMRow),
          (∀ x ∈ ls, x.2.1.length = s ∧ x.2.1.getD row.1 0 = 0) →
          ∀ (u : List ℚ) (q : RawPoly), u.length = s → u.getD row.1 0 = 0 →
          (fglmReduce ls u q).1.getD row.1 0 = 0 := by
        intro ls; induction ls with
        | nil => intro _ u _ _ hu; exact hu
        | cons x xs ihx =>
          intro hls u q hul hu0
          obtain ⟨hxl, hx0⟩ := hls x List.mem_cons_self
          refine ihx (fun y hy ↦ hls y (List.mem_cons_of_mem x hy)) _ _
            (by simp [hul, hxl]) ?_
          simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
            List.getElem?_eq_getElem (hul ▸ hpiv_lt),
            List.getElem?_eq_getElem (hxl ▸ hpiv_lt)] at hu0 hx0 ⊢
          simp [hu0, hx0]
      have hpiv0 := hpiv_still rs
        (fun x hx ↦ ⟨(hrows x (List.mem_cons_of_mem row hx)).2.1, hzero_rs x hx⟩)
        v₁ p₁ hv₁_len hv₁_piv
      refine ⟨hl2, hwf2, hev2, fun x hx ↦ ?_, fun α hα ↦ ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hxs
        · exact hpiv0
        · exact hz2 x hxs
      · have hsplit : rawToMvPoly r (fglmReduce rs v₁ p₁).2 - rawToMvPoly r p =
            (rawToMvPoly r (fglmReduce rs v₁ p₁).2 - rawToMvPoly r p₁) -
              MvPolynomial.C c * rawToMvPoly r row.2.2.2 := by
          rw [hp₁_mv, hsm_mv]; ring
        change α ∈ (rawToMvPoly r (fglmReduce rs v₁ p₁).2 - rawToMvPoly r p).support at hα
        rw [hsplit] at hα
        rcases Finset.mem_union.1 (Finsupp.support_sub hα) with h1 | h2
        · exact hdiff2 α h1
        · have hnz : (rawToMvPoly r row.2.2.2).coeff α ≠ 0 := by
            have h2' : (MvPolynomial.C c * rawToMvPoly r row.2.2.2).coeff α ≠ 0 :=
              mem_support_iff.1 h2
            rw [coeff_C_mul] at h2'
            exact right_ne_zero_of_mul h2'
          have hc := coeff_rawToMvPoly_of_wf hrwf α
          cases hf : row.2.2.2.find? (fun t ↦ decide (t.1 = monomToRaw α)) with
          | none => rw [hf] at hc; exact absurd hc hnz
          | some t =>
            have hteq : t.1 = monomToRaw α := of_decide_eq_true
              (List.find?_some (p := fun u : RawMonom × ℚ ↦ decide (u.1 = monomToRaw α)) hf)
            exact hteq ▸ hrB t (List.mem_of_find?_eq_some hf)
  -- Loop invariant across any prefix `pref <+: monoms`:
  have hinv : ∀ pref, pref <+: monoms →
      let st := pref.foldl (fglmStep pts) ([], [])
      let G := st.1
      let rows := st.2
      let B := rows.map fun row ↦ row.2.2.1
      (rows.map Prod.fst).Nodup ∧
      (∀ row ∈ rows, row.1 < s ∧ row.2.1.length = s ∧ row.2.1.getD row.1 0 = 1 ∧
        (∀ j < s, row.2.1.getD j 0 =
          eval (listToPoint r (pts.getD j [])) (rawToMvPoly r row.2.2.2)) ∧
        row.2.2.1 ∈ pref ∧ RawPoly.WF r row.2.2.2 ∧ (∀ t ∈ row.2.2.2, t.1 ∈ B) ∧
        (∃ c : ℚ, c ≠ 0 ∧ (row.2.2.1, c) ∈ row.2.2.2)) ∧
      rows.Pairwise (fun r₁ r₂ ↦ r₂.2.1.getD r₁.1 0 = 0) ∧
      (∀ g ∈ G, RawPoly.WF r g ∧ ∃ q tail, g = (q, 1) :: tail ∧ q ∈ pref ∧
        rawToMvPoly r g ∈ vanishingIdeal ℚ S ∧
        ∀ t ∈ tail, t.1 ∈ B ∧ rawMonomLt t.1 q = true) ∧
      (∀ g ∈ G, ∀ b ∈ B, ¬ rawToMonom r (g.headD ([], 0)).1 ≤ rawToMonom r b) ∧
      G.Pairwise (fun g₁ g₂ ↦
        ¬ rawToMonom r (g₁.headD ([], 0)).1 ≤ rawToMonom r (g₂.headD ([], 0)).1 ∧
        ¬ rawToMonom r (g₂.headD ([], 0)).1 ≤ rawToMonom r (g₁.headD ([], 0)).1) ∧
      (∀ μ ∈ pref, μ ∈ B ∨ ∃ g ∈ G, rawToMonom r (g.headD ([], 0)).1 ≤ rawToMonom r μ) ∧
      (∀ P : MvPolynomial (Fin r) ℚ,
        (∀ α ∈ P.support, monomToRaw α ∈ B) →
        (∀ row ∈ rows, eval (listToPoint r (pts.getD row.1 [])) P = 0) → P = 0) := by
    intro pref hpref
    induction pref using List.reverseRecOn with
    | nil =>
      refine ⟨.nil, by simp, .nil, by simp, by simp, .nil, by simp, fun P hP _ ↦ ?_⟩
      by_contra hne
      obtain ⟨α, hα⟩ := support_nonempty.2 hne
      cases hP α hα
    | append_singleton ps μ ih =>
      obtain ⟨rest, hfull⟩ := hpref
      have hps_pref : ps <+: monoms := ⟨μ :: rest, by simpa using hfull⟩
      have hμ_mon : μ ∈ monoms := by rw [← hfull]; simp
      obtain ⟨hμ_wf, _⟩ := (hmon_mem μ).1 hμ_mon
      have hps_lt : ∀ ν ∈ ps, rawMonomLt ν μ = true := by
        intro ν hν
        have hpw_pre : (ps ++ [μ]).Pairwise (fun a b ↦ rawMonomLt a b = true) := by
          have heq_m : (ps ++ [μ]) ++ rest = monoms := by simpa using hfull
          have hpw_m : monoms.Pairwise (fun a b ↦ rawMonomLt a b = true) := hmon_pw
          rw [← heq_m] at hpw_m
          exact (List.pairwise_append.1 hpw_m).1
        exact (List.pairwise_append.1 hpw_pre).2.2 ν hν μ (by simp)
      obtain ⟨hpiv_nd, hrows, hrows_pw, hG, hGB_ndiv, hG_pw, hcov, hlin⟩ := ih hps_pref
      set st := ps.foldl (fglmStep pts) ([], [])
      set G := st.1; set rows := st.2; set B := rows.map fun row ↦ row.2.2.1
      have hB_lt : ∀ b ∈ B, rawMonomLt b μ = true ∧ b ≠ μ := fun b hb ↦ by
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hb
        have hlt := hps_lt _ (hrows row hrow).2.2.2.2.1
        exact ⟨hlt, fun heq ↦ by rw [heq, rawMonomLt_irrefl] at hlt; cases hlt⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [fglmStep]
      change _ ∧ _
      by_cases hdiv : (G.any fun g ↦ (rawMonomDiv μ (g.headD ([], 0)).1).isSome) = true
      · rw [ite_eq_left hdiv]
        obtain ⟨g, hg, hsome⟩ := List.any_eq_true.1 hdiv
        obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
        obtain ⟨hg_wf, q, tail, rfl, _, _, _⟩ := hG g hg
        have hq_wf := (hg_wf.1 (q, 1) List.mem_cons_self).1
        obtain ⟨_, hadd, _⟩ := (rawMonomDiv_spec hμ_wf hq_wf).1 ν hν
        refine ⟨hpiv_nd,
          fun row hr ↦ by
            have h := hrows row hr
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, List.mem_append_left _ h.2.2.2.2.1, h.2.2.2.2.2⟩,
          hrows_pw,
          fun g' hg' ↦ by
            obtain ⟨hw, q', tl', he, hqp, hvi, htl⟩ := hG g' hg'
            exact ⟨hw, q', tl', he, List.mem_append_left _ hqp, hvi, htl⟩,
          hGB_ndiv, hG_pw,
          fun ν' hν' ↦ by
            rcases List.mem_append.1 hν' with h1 | h2
            · exact hcov ν' h1
            · rw [List.mem_singleton.1 h2]
              exact Or.inr ⟨(q, 1) :: tail, hg, by simp [← hadd]⟩,
          hlin⟩
      · rw [ite_eq_right hdiv]
        have hnot_div : ∀ g ∈ G, ¬ rawToMonom r (g.headD ([], 0)).1 ≤ rawToMonom r μ := by
          intro g hg
          obtain ⟨hg_wf, q, tail, rfl, _, _, _⟩ := hG g hg
          have hq_wf := (hg_wf.1 (q, 1) List.mem_cons_self).1
          cases hd : rawMonomDiv μ q with
          | none => exact (rawMonomDiv_spec hμ_wf hq_wf).2 hd
          | some ν =>
            exact absurd (List.any_eq_true.2 ⟨(q, 1) :: tail, hg, by simp [hd]⟩) hdiv
        set v₀ := pts.map fun pt ↦ evalRawMonom pt μ
        have hp₀_wf : RawPoly.WF r [(μ, 1)] :=
          ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨hμ_wf, one_ne_zero⟩,
            List.pairwise_singleton _ _⟩
        have hv₀_ev : ∀ j < s,
            v₀.getD j 0 = eval (listToPoint r (pts.getD j [])) (rawToMvPoly r [(μ, 1)]) := by
          intro j hj
          have hget : v₀.getD j 0 = evalRawMonom (pts.getD j []) μ := by
            simp [v₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rw [hget, rawToMvPoly_singleton, eval_rawMonom_eq r _ hμ_wf]
        obtain ⟨hvl, hpwf, hvev, hvz, hdiff⟩ := hred_spec rows B
          (fun row hr ↦ by
            have h := hrows row hr
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
          hrows_pw v₀ [(μ, 1)] (by simp [v₀, s]) hp₀_wf hv₀_ev
        set vp := fglmReduce rows v₀ [(μ, 1)]
        have hvp_coeff_μ : (rawToMvPoly r vp.2).coeff (rawToMonom r μ) = 1 := by
          have h0 : (rawToMvPoly r vp.2 - rawToMvPoly r [(μ, 1)]).coeff (rawToMonom r μ) = 0 := by
            by_contra hnz
            have hb := hdiff _ (mem_support_iff.2 hnz)
            rw [monomToRaw_rawToMonom hμ_wf] at hb
            exact (hB_lt μ hb).2 rfl
          rw [coeff_sub, rawToMvPoly_singleton, coeff_monomial] at h0
          simp only [↓reduceIte] at h0
          linarith
        have hvp_other : ∀ t ∈ vp.2, t.1 ≠ μ → t.1 ∈ B ∧ rawMonomLt t.1 μ = true := by
          intro t ht hne
          have htwf := (hpwf.1 t ht).1
          have htnz := (hpwf.1 t ht).2
          have htc : (rawToMvPoly r vp.2).coeff (rawToMonom r t.1) = t.2 := by
            rw [coeff_rawToMvPoly_of_wf hpwf, monomToRaw_rawToMonom htwf]
            cases hf : vp.2.find? (fun u ↦ decide (u.1 = t.1)) with
            | none => have := List.find?_eq_none.1 hf t ht; simp at this
            | some u =>
              have hum := List.mem_of_find?_eq_some hf
              have hue := of_decide_eq_true
                (List.find?_some (p := fun v : RawMonom × ℚ ↦ decide (v.1 = t.1)) hf)
              have hnd : vp.2.Pairwise (fun a b ↦ a.1 ≠ b.1) :=
                hpwf.2.imp fun h he ↦ by rw [he, rawMonomLt_irrefl] at h; cases h
              have : u = t := by
                clear hf; generalize vp.2 = L at hnd hum ht
                induction L with
                | nil => cases ht
                | cons w ws ihw =>
                  obtain ⟨hw, hws⟩ := List.pairwise_cons.1 hnd
                  rcases List.mem_cons.1 hum with rfl | h1 <;>
                    rcases List.mem_cons.1 ht with rfl | h2
                  · rfl
                  · exact absurd hue (hw _ h2)
                  · exact absurd hue.symm (hw _ h1)
                  · exact ihw hws h1 h2
              rw [this]
          have hne_m : rawToMonom r μ ≠ rawToMonom r t.1 := fun h ↦
            hne (by rw [← monomToRaw_rawToMonom htwf, ← h, monomToRaw_rawToMonom hμ_wf])
          have hdiff_nz : (rawToMvPoly r vp.2 - rawToMvPoly r [(μ, 1)]).coeff
              (rawToMonom r t.1) ≠ 0 := by
            rw [coeff_sub, htc, rawToMvPoly_singleton, coeff_monomial]
            simp only [hne_m, ↓reduceIte, sub_zero]
            exact htnz
          have hb := hdiff _ (mem_support_iff.2 hdiff_nz)
          rw [monomToRaw_rawToMonom htwf] at hb
          exact ⟨hb, (hB_lt t.1 hb).1⟩
        have hvp_cons : ∃ tail, vp.2 = (μ, 1) :: tail ∧
            ∀ t ∈ tail, t.1 ∈ B ∧ rawMonomLt t.1 μ = true := by
          have hμ_mem : (μ, (1 : ℚ)) ∈ vp.2 := by
            have hc := coeff_rawToMvPoly_of_wf hpwf (rawToMonom r μ)
            rw [hvp_coeff_μ, monomToRaw_rawToMonom hμ_wf] at hc
            cases hf : vp.2.find? (fun t ↦ decide (t.1 = μ)) with
            | none => rw [hf] at hc; exact absurd hc one_ne_zero
            | some t =>
              rw [hf] at hc
              have htm := List.mem_of_find?_eq_some hf
              have hte := of_decide_eq_true
                (List.find?_some (p := fun u : RawMonom × ℚ ↦ decide (u.1 = μ)) hf)
              rcases t with ⟨tm, tq⟩; dsimp at hte hc; subst hte hc; exact htm
          cases hvp : vp.2 with
          | nil => rw [hvp] at hμ_mem; cases hμ_mem
          | cons hd tl =>
            have hpw_c := List.pairwise_cons.1 (hvp ▸ hpwf.2)
            rcases List.mem_cons.1 (hvp ▸ hμ_mem) with heq | htl
            · subst heq
              exact ⟨tl, rfl, fun t ht ↦ hvp_other t (hvp ▸ List.mem_cons_of_mem _ ht) fun he ↦ by
                have := hpw_c.1 t ht; rw [he, rawMonomLt_irrefl] at this; cases this⟩
            · have hlt1 := hpw_c.1 (μ, 1) htl
              have hne_hd : hd.1 ≠ μ := fun h ↦ by rw [h, rawMonomLt_irrefl] at hlt1; cases hlt1
              have hlt2 := (hvp_other hd (hvp ▸ List.mem_cons_self) hne_hd).2
              have := rawMonomLt_trans hlt1 hlt2; rw [rawMonomLt_irrefl] at this; cases this
        obtain ⟨tail, hvp_eq, htail_B⟩ := hvp_cons
        cases hfnz : firstNonzeroRat vp.1 with
        | none =>
          have hvan : rawToMvPoly r vp.2 ∈ vanishingIdeal ℚ S := by
            intro x hx
            obtain ⟨pt, hpt, rfl⟩ := hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpt
            have hnone := List.find?_eq_none.1 hfnz j (List.mem_range.2 (hvl.symm ▸ hj))
            simp only [decide_eq_true_eq, not_not] at hnone
            have hev := hvev j hj
            have hpts_j : pts.getD j [] = pts[j] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
            rw [hpts_j] at hev
            exact hev.symm.trans hnone
          refine ⟨hpiv_nd,
            fun row hr ↦ by
              have h := hrows row hr
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, List.mem_append_left _ h.2.2.2.2.1,
                h.2.2.2.2.2⟩,
            hrows_pw,
            fun g' hg' ↦ ?_,
            fun g' hg' b hb ↦ ?_,
            List.pairwise_append.2 ⟨hG_pw, List.pairwise_singleton _ _, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩,
            fun ν hν ↦ ?_,
            hlin⟩
          · rcases List.mem_append.1 hg' with h1 | h2
            · obtain ⟨hw, q', tl', he, hqp, hvi, htl⟩ := hG g' h1
              exact ⟨hw, q', tl', he, List.mem_append_left _ hqp, hvi, htl⟩
            · rw [List.mem_singleton.1 h2]
              exact ⟨hpwf, μ, tail, hvp_eq, by simp, hvan, htail_B⟩
          · rcases List.mem_append.1 hg' with h1 | h2
            · exact hGB_ndiv g' h1 b hb
            · rw [List.mem_singleton.1 h2, hvp_eq]
              dsimp only [List.headD_cons]
              intro hle
              obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hb
              have hbm : row.2.2.1 ∈ monoms := hps_pref.subset (hrows row hrow).2.2.2.2.1
              have hb_wf := ((hmon_mem _).1 hbm).1
              exact not_lt_of_ge (_root_.MonomialOrder.degLex.toSyn_monotone hle)
                ((rawMonomLt_iff_degLex_lt hb_wf hμ_wf).1 (hB_lt _ hb).1)
          · rw [List.mem_singleton.1 hg₂, hvp_eq]
            dsimp only [List.headD_cons]
            refine ⟨hnot_div g₁ hg₁, fun hle ↦ ?_⟩
            obtain ⟨hg₁_wf, q₁, _, rfl, hq₁_ps, _, _⟩ := hG g₁ hg₁
            have hq₁_wf := (hg₁_wf.1 (q₁, 1) List.mem_cons_self).1
            exact not_lt_of_ge (_root_.MonomialOrder.degLex.toSyn_monotone hle)
              ((rawMonomLt_iff_degLex_lt hq₁_wf hμ_wf).1 (hps_lt q₁ hq₁_ps))
          · rcases List.mem_append.1 hν with h1 | h2
            · rcases hcov ν h1 with hb | ⟨g', hg', hle⟩
              · exact Or.inl hb
              · exact Or.inr ⟨g', List.mem_append_left _ hg', hle⟩
            · rw [List.mem_singleton.1 h2]
              exact Or.inr ⟨vp.2, by simp, by simp [hvp_eq]⟩
        | some piv =>
          have hpiv_lt : piv < s := hvl ▸ List.mem_range.1 (List.mem_of_find?_eq_some hfnz)
          have hpiv_nz : vp.1.getD piv 0 ≠ 0 := of_decide_eq_true
            (List.find?_some (p := fun k : ℕ ↦ decide (vp.1.getD k 0 ≠ 0)) hfnz)
          have hpiv_1 : vp.1.getD piv 1 = vp.1.getD piv 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hvl ▸ hpiv_lt)]
          set inv : ℚ := (vp.1.getD piv 1)⁻¹
          have hinv_nz : inv ≠ 0 := inv_ne_zero (hpiv_1 ▸ hpiv_nz)
          set vn := vp.1.map (inv * ·)
          set pn := rawPolySmul inv vp.2
          obtain ⟨hpn_wf, hpn_mv⟩ := rawPolySmul_spec inv hpwf
          have hvn_get : ∀ j < s, vn.getD j 0 = inv * vp.1.getD j 0 := fun j hj ↦ by
            simp [vn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hvl ▸ hj)]
          have hpiv_fresh : piv ∉ rows.map Prod.fst := fun hm ↦ by
            obtain ⟨row, hr, rfl⟩ := List.mem_map.1 hm; exact hpiv_nz (hvz row hr)
          set B' := (rows ++ [(piv, vn, μ, pn)]).map fun row ↦ row.2.2.1
          have hB'_eq : B' = B ++ [μ] := by simp [B', B]
          have hpn_B' : ∀ t ∈ pn, t.1 ∈ B' := fun t ht ↦ by
            rw [show pn = rawPolySmul inv vp.2 from rfl, rawPolySmul_of_ne hinv_nz] at ht
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
            rw [hvp_eq] at hu; rw [hB'_eq]
            rcases List.mem_cons.1 hu with rfl | htl
            · simp
            · exact List.mem_append_left _ (htail_B u htl).1
          refine ⟨by
              rw [List.map_append, List.map_singleton]
              exact List.nodup_append.2 ⟨hpiv_nd, List.nodup_singleton piv,
                fun a ha b hb heq ↦ hpiv_fresh
                  (by simp only [List.mem_singleton] at hb; subst hb; exact heq ▸ ha)⟩,
            fun row hr ↦ ?_,
            List.pairwise_append.2 ⟨hrows_pw, List.pairwise_singleton _ _, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩,
            fun g' hg' ↦ ?_,
            fun g' hg' b hb ↦ ?_,
            hG_pw,
            fun ν hν ↦ ?_,
            fun P hP hP0 ↦ ?_⟩
          · rcases List.mem_append.1 hr with h1 | h2
            · obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hrows row h1
              exact ⟨h1', h2', h3', h4', List.mem_append_left _ h5', h6',
                fun t ht ↦ by rw [hB'_eq]; exact List.mem_append_left _ (h7' t ht), h8'⟩
            · rw [List.mem_singleton.1 h2]
              refine ⟨hpiv_lt, by simp [hvl],
                by rw [hvn_get piv hpiv_lt, ← hpiv_1]; exact inv_mul_cancel₀ (hpiv_1 ▸ hpiv_nz),
                fun j hj ↦ by rw [hvn_get j hj, hvev j hj, hpn_mv, map_mul, eval_C],
                by simp, hpn_wf, hpn_B',
                ⟨inv, hinv_nz, by
                  change (μ, inv) ∈ rawPolySmul inv vp.2
                  rw [rawPolySmul_of_ne hinv_nz, hvp_eq]
                  exact List.mem_map.2 ⟨(μ, 1), List.mem_cons_self, by simp⟩⟩⟩
          · rw [List.mem_singleton.1 hr₂, hvn_get r₁.1 (hrows r₁ hr₁).1, hvz r₁ hr₁, mul_zero]
          · obtain ⟨hw, q', tl', he, hqp, hvi, htl⟩ := hG g' hg'
            exact ⟨hw, q', tl', he, List.mem_append_left _ hqp, hvi,
              fun t ht ↦ ⟨by rw [hB'_eq]; exact List.mem_append_left _ (htl t ht).1, (htl t ht).2⟩⟩
          · rw [hB'_eq] at hb
            rcases List.mem_append.1 hb with h1 | h2
            · exact hGB_ndiv g' hg' b h1
            · rw [List.mem_singleton.1 h2]; exact hnot_div g' hg'
          · rw [hB'_eq]
            rcases List.mem_append.1 hν with h1 | h2
            · rcases hcov ν h1 with hb | hg'
              · exact Or.inl (List.mem_append_left _ hb)
              · exact Or.inr hg'
            · rw [List.mem_singleton.1 h2]; exact Or.inl (by simp)
          · -- 4-line linear-independence step on `B' = B ++ [μ]`!
            set cμ := P.coeff (rawToMonom r μ)
            set Q : MvPolynomial (Fin r) ℚ := P - C cμ * rawToMvPoly r vp.2
            have hQ_supp : ∀ α ∈ Q.support, monomToRaw α ∈ B := fun α hα ↦ by
              have hnz := mem_support_iff.1 hα
              have hne_μ : α ≠ rawToMonom r μ := fun he ↦ hnz (by
                subst he
                rw [coeff_sub, coeff_C_mul, hvp_coeff_μ, mul_one, sub_self])
              have hne_raw : monomToRaw α ≠ μ := fun he ↦ hne_μ (by
                rw [← he, rawToMonom_monomToRaw])
              rcases Finset.mem_union.1 (Finsupp.support_sub hα) with h1 | h2
              · have hb' := hP α h1; rw [hB'_eq] at hb'
                rcases List.mem_append.1 hb' with hb | hm
                · exact hb
                · exact absurd (List.mem_singleton.1 hm) hne_raw
              · have hvp_nz : (rawToMvPoly r vp.2).coeff α ≠ 0 :=
                  right_ne_zero_of_mul (by simpa [coeff_C_mul] using mem_support_iff.1 h2)
                have hc := coeff_rawToMvPoly_of_wf hpwf α
                cases hf : vp.2.find? (fun t ↦ decide (t.1 = monomToRaw α)) with
                | none => rw [hf] at hc; exact absurd hc hvp_nz
                | some t =>
                  have hte := of_decide_eq_true
                    (List.find?_some (p := fun u : RawMonom × ℚ ↦ decide (u.1 = monomToRaw α)) hf)
                  exact hte ▸ (hvp_other t (List.mem_of_find?_eq_some hf) (hte.symm ▸ hne_raw)).1
            have hQ0 : Q = 0 := hlin Q hQ_supp fun row hrow ↦ by
              rw [map_sub, map_mul, eval_C, hP0 row (List.mem_append_left _ hrow),
                ← hvev row.1 (hrows row hrow).1, hvz row hrow, mul_zero, sub_zero]
            have hP_eq : P = C cμ * rawToMvPoly r vp.2 := sub_eq_zero.1 hQ0
            have hev_piv := hP0 (piv, vn, μ, pn)
              (List.mem_append_right _ (List.mem_singleton_self _))
            dsimp only at hev_piv
            rw [hP_eq, map_mul, eval_C, ← hvev piv hpiv_lt] at hev_piv
            rw [hP_eq, (mul_eq_zero.1 hev_piv).resolve_right hpiv_nz, map_zero, zero_mul]
  -- Instantiate at `pref = monoms = enumMonomsUpTo r s`!
  obtain ⟨hpiv_nd, hrows, _, hG, hGB_ndiv, hG_pw, hcov, hlin⟩ :=
    hinv monoms (List.prefix_refl monoms)
  set st := monoms.foldl (fglmStep pts) ([], [])
  set G := st.1; set rows := st.2; set B := rows.map fun row ↦ row.2.2.1
  have hB_len : B.length ≤ s := by
    have hsub : (rows.map Prod.fst).toFinset ⊆ Finset.range s := fun k hk ↦ by
      obtain ⟨row, hr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
      exact Finset.mem_range.2 (hrows row hr).1
    calc B.length = (rows.map Prod.fst).length := by simp [B]
      _ = (rows.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hpiv_nd).symm
      _ ≤ (Finset.range s).card := Finset.card_le_card hsub
      _ = s := Finset.card_range s
  have hB_wf : ∀ b ∈ B, RawMonom.WF r b ∧ b.length ≤ s := fun b hb ↦ by
    obtain ⟨row, hr, rfl⟩ := List.mem_map.1 hb
    exact (hmon_mem _).1 (hrows row hr).2.2.2.2.1
  have hlin_S : ∀ P : MvPolynomial (Fin r) ℚ,
      (∀ α ∈ P.support, monomToRaw α ∈ B) → (∀ x ∈ S, eval x P = 0) → P = 0 :=
    fun P hP hP0 ↦ hlin P hP fun row hr ↦ by
      have hj := (hrows row hr).1
      refine hP0 _ ⟨pts[row.1], List.getElem_mem hj, ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hG_pos : ∀ g ∈ G, 1 ≤ (g.headD ([], 0)).1.length := fun g hg ↦ by
    obtain ⟨_, q, tail, rfl, _, hvan, htl⟩ := hG g hg
    dsimp only [List.headD_cons]
    by_contra h0
    have hq_nil : q = [] := List.length_eq_zero_iff.1 (by omega)
    subst hq_nil
    have htl_nil : tail = [] := by
      cases htl_c : tail with
      | nil => rfl
      | cons t ts =>
        have hlt := (htl t (htl_c ▸ List.mem_cons_self)).2
        rw [not_rawMonomLt_nil] at hlt; cases hlt
    rw [htl_nil] at hvan
    have h1 := hvan (listToPoint r pts[0]) ⟨pts[0], List.getElem_mem hs_pos, rfl⟩
    rw [rawToMvPoly_const_one, map_one] at h1
    exact one_ne_zero h1
  have hnil_mem : [] ∈ B := by
    have hm : [] ∈ monoms := (hmon_mem []).2 ⟨RawMonom.wf_nil r, by simp⟩
    rcases hcov [] hm with hb | ⟨g, hg, hle⟩
    · exact hb
    · have hpos := hG_pos g hg
      obtain ⟨hg_wf, q, _, rfl, _, _, _⟩ := hG g hg
      have hqw := (hg_wf.1 (q, 1) List.mem_cons_self).1
      have hdle := degree_le_of_le hle
      have hnil_wf : RawMonom.WF r [] := RawMonom.wf_nil r
      dsimp only [List.headD_cons] at hpos hqw hdle
      rw [degree_rawToMonom hqw, degree_rawToMonom hnil_wf, List.length_nil] at hdle
      omega
  -- Every WF monomial `μ` of ANY degree is in `B` iff not divisible by any `LM(G)`!
  have hB_iff : ∀ μ : RawMonom, RawMonom.WF r μ →
      (μ ∈ B ↔ ∀ g ∈ G, ¬ rawToMonom r (g.headD ([], 0)).1 ≤ rawToMonom r μ) := by
    intro μ hμ
    refine ⟨fun hb g hg ↦ hGB_ndiv g hg μ hb, fun hndiv ↦ ?_⟩
    by_cases hle : μ.length ≤ s
    · exact (hcov μ ((hmon_mem μ).2 ⟨hμ, hle⟩)).resolve_right fun ⟨g, hg, h⟩ ↦ hndiv g hg h
    · -- Divisor chain `μ.take 0, μ.take 1, …, μ.take s` gives `s + 1` distinct elements of `B`!
      exfalso
      have htk_wf : ∀ k, RawMonom.WF r (μ.take k) := fun k ↦
        ⟨hμ.1.sublist (List.take_sublist k μ), fun x hx ↦ hμ.2 x (List.mem_of_mem_take hx)⟩
      have htk_le : ∀ k, rawToMonom r (μ.take k) ≤ rawToMonom r μ := fun k ↦ by
        conv_rhs => rw [← List.take_append_drop k μ, rawToMonom_append]
        exact le_self_add
      have htk_B : ∀ k ∈ Finset.range (s + 1), μ.take k ∈ B := fun k hk ↦ by
        have hks : k ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hlen : (μ.take k).length = k := List.length_take_of_le (by omega)
        exact (hcov (μ.take k) ((hmon_mem _).2 ⟨htk_wf k, hlen.le.trans hks⟩)).resolve_right
          fun ⟨g, hg, hdiv⟩ ↦ hndiv g hg (hdiv.trans (htk_le k))
      have htk_inj : Set.InjOn (fun k ↦ μ.take k) (Finset.range (s + 1) : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        have h1 : (μ.take k₁).length = k₁ :=
          List.length_take_of_le (by have := Finset.mem_range.1 hk₁; omega)
        have h2 : (μ.take k₂).length = k₂ :=
          List.length_take_of_le (by have := Finset.mem_range.1 hk₂; omega)
        exact h1.symm.trans ((congrArg List.length heq).trans h2)
      have hsub : (Finset.range (s + 1)).image (fun k ↦ μ.take k) ⊆ B.toFinset := fun x hx ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        exact List.mem_toFinset.2 (htk_B k hk)
      have hcard := (Finset.card_le_card hsub).trans (List.toFinset_card_le B)
      rw [Finset.card_image_of_injOn htk_inj, Finset.card_range] at hcard
      omega
  -- Deduce `degLex.IsReducedGroebnerBasis Gset (vanishingIdeal ℚ S)`!
  set Gset : Set (MvPolynomial (Fin r) ℚ) := ↑((G.map (rawToMvPoly r)).toFinset)
  have hGB : _root_.MonomialOrder.degLex.IsGroebnerBasis Gset (vanishingIdeal ℚ S) := by
    refine (_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun _ _ hg0 ↦ _root_.MonomialOrder.degLex.isUnit_leadingCoeff.2 hg0)).2 ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      obtain ⟨_, _, _, _, _, hvan, _⟩ := hG g hg; exact hvan
    · intro p hp hp0
      classical
      by_contra hnone; push Not at hnone
      have hGset_unit : ∀ g ∈ Gset, IsUnit (_root_.MonomialOrder.degLex.leadingCoeff g) := by
        intro g hg
        obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
        obtain ⟨hgw, _, _, rfl, _, _, _⟩ := hG g0 hg0
        exact _root_.MonomialOrder.degLex.isUnit_leadingCoeff.2 (rawToMvPoly_cons_leading hgw).1
      obtain ⟨q, rem, hfq, hqdeg, hrem_ndiv⟩ := _root_.MonomialOrder.degLex.div_set hGset_unit p
      have hrem_mem : rem ∈ vanishingIdeal ℚ S := by
        have hlin_mem : Finsupp.linearCombination _ (fun b : Gset ↦ (b : MvPolynomial (Fin r) ℚ))
            q ∈ vanishingIdeal ℚ S := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          refine (vanishingIdeal ℚ S).sum_mem fun b _ ↦ ?_
          obtain ⟨g, hg, he⟩ := List.mem_map.1 (List.mem_toFinset.1 b.2)
          obtain ⟨_, _, _, _, _, hvan, _⟩ := hG g hg
          rw [smul_eq_mul]; exact (vanishingIdeal ℚ S).mul_mem_left _ (he ▸ hvan)
        have : rem = p - Finsupp.linearCombination _ (fun b : Gset ↦ (b : MvPolynomial (Fin r) ℚ))
            q := eq_sub_of_add_eq' hfq.symm
        rw [this]; exact (vanishingIdeal ℚ S).sub_mem hp hlin_mem
      have hrem_B : ∀ α ∈ rem.support, monomToRaw α ∈ B := fun α hα ↦
        (hB_iff _ (monomToRaw_wf α)).2 fun g hg hle ↦ by
          obtain ⟨hgw, qg, tl, rfl, _, _, _⟩ := hG g hg
          obtain ⟨_, hgd, _, _⟩ := rawToMvPoly_cons_leading hgw
          have hgm : rawToMvPoly r ((qg, 1) :: tl) ∈ Gset :=
            List.mem_toFinset.2 (List.mem_map_of_mem hg)
          rw [rawToMonom_monomToRaw] at hle
          exact hrem_ndiv α hα _ hgm (hgd ▸ hle)
      have hrem0 : rem = 0 := hlin_S rem hrem_B fun x hx ↦ hrem_mem x hx
      rw [hrem0, add_zero] at hfq
      set dp := _root_.MonomialOrder.degLex.degree p
      have hc_nz : p.coeff dp ≠ 0 :=
        _root_.MonomialOrder.degLex.coeff_degree_ne_zero_iff.2 hp0
      rw [hfq, Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum] at hc_nz
      obtain ⟨b, _, hcb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_nz
      rw [smul_eq_mul, mul_comm] at hcb
      have hqb_nz : q b ≠ 0 := fun h0 ↦ hcb (by simp [h0])
      have hb_nz : (b : MvPolynomial (Fin r) ℚ) ≠ 0 := fun h0 ↦ hcb (by simp [h0])
      have hdp_le : _root_.MonomialOrder.degLex.toSyn dp ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree (b.1 * q b)) :=
        _root_.MonomialOrder.degLex.le_degree (mem_support_iff.2 hcb)
      have heq_deg := _root_.MonomialOrder.degLex.toSyn.injective (le_antisymm (hqdeg b) hdp_le)
      rw [_root_.MonomialOrder.degLex.degree_mul hb_nz hqb_nz] at heq_deg
      exact hnone b.1 b.2 hb_nz (heq_deg ▸ le_self_add)
  have hred : _root_.MonomialOrder.degLex.IsReducedGroebnerBasis Gset (vanishingIdeal ℚ S) := by
    refine ⟨hGB, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p₁ hp₁ α hα p₂ hp₂ hne hle ↦ ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      obtain ⟨hgw, q, tl, rfl, _, _, _⟩ := hG g hg
      exact (rawToMvPoly_cons_leading hgw).1
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
      obtain ⟨hgw, q, tl, rfl, _, _, _⟩ := hG g hg
      exact (rawToMvPoly_cons_leading hgw).2.2.1
    · obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp₁)
      obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp₂)
      have hne_g : g₂ ≠ g₁ := fun h ↦ hne (congrArg (rawToMvPoly r) h)
      obtain ⟨hgw₁, q₁, tl₁, rfl, _, _, htl₁⟩ := hG g₁ hg₁
      obtain ⟨hgw₂, q₂, tl₂, rfl, _, _, _⟩ := hG g₂ hg₂
      rw [(rawToMvPoly_cons_leading hgw₂).2.1] at hle
      have hc := coeff_rawToMvPoly_of_wf hgw₁ α
      cases hf : ((q₁, (1 : ℚ)) :: tl₁).find? (fun t ↦ decide (t.1 = monomToRaw α)) with
      | none => rw [hf] at hc; exact mem_support_iff.1 hα hc
      | some t =>
        have htm := List.mem_of_find?_eq_some hf
        have hte := of_decide_eq_true
          (List.find?_some (p := fun u : RawMonom × ℚ ↦ decide (u.1 = monomToRaw α)) hf)
        have hle' : rawToMonom r q₂ ≤ rawToMonom r t.1 := by rwa [hte, rawToMonom_monomToRaw]
        rcases List.mem_cons.1 htm with rfl | htl
        · obtain ⟨i₁, hi₁, he₁⟩ := List.getElem_of_mem hg₁
          obtain ⟨i₂, hi₂, he₂⟩ := List.getElem_of_mem hg₂
          have hne_i : i₁ ≠ i₂ :=
            fun h ↦ hne_g (he₂.symm.trans ((by simp [h] : G[i₂] = G[i₁]).trans he₁))
          rcases lt_or_gt_of_ne hne_i with hlt | hgt
          · have hpw := List.pairwise_iff_getElem.1 hG_pw i₁ i₂ hi₁ hi₂ hlt
            rw [he₁, he₂] at hpw; exact hpw.2 hle'
          · have hpw := List.pairwise_iff_getElem.1 hG_pw i₂ i₁ hi₂ hi₁ hgt
            rw [he₁, he₂] at hpw; exact hpw.1 hle'
        · exact hGB_ndiv ((q₂, 1) :: tl₂) hg₂ t.1 (htl₁ t htl).1 hle'
  refine ⟨hred, fun g hg ↦ ?_, hnil_mem, hB_len, hB_wf, hB_iff, hlin_S⟩
  have hpos := hG_pos g hg
  obtain ⟨hgw, q, tl, rfl, hqm, hvan, htl⟩ := hG g hg
  exact ⟨hgw, q, tl, rfl, by simpa using hpos, ((hmon_mem q).1 hqm).2, hvan, htl⟩

/-- Embed a `RawMonom` on `Fin r` into `Fin n` along a strictly ascending list `Y : List ℕ`. -/
@[expose]
def embedRawMonom (Y : List ℕ) (μ : RawMonom) : RawMonom :=
  μ.map fun i ↦ Y.getD i 0

/-- `embedRawMonom Y [] = []`. -/
theorem embedRawMonom_nil (Y : List ℕ) : embedRawMonom Y [] = [] := rfl

/-- `embedRawMonom Y (i :: μ) = Y.getD i 0 :: embedRawMonom Y μ`. -/
theorem embedRawMonom_cons (Y : List ℕ) (i : ℕ) (μ : RawMonom) :
    embedRawMonom Y (i :: μ) = Y.getD i 0 :: embedRawMonom Y μ := rfl

/-- Embed a `RawPoly` on `Fin r` into `Fin n` along a strictly ascending list `Y : List ℕ`. -/
@[expose]
def embedRawPoly (Y : List ℕ) (g : RawPoly) : RawPoly :=
  g.map fun t ↦ (embedRawMonom Y t.1, t.2)

/-- `embedRawPoly Y [] = []`. -/
theorem embedRawPoly_nil (Y : List ℕ) : embedRawPoly Y [] = [] := rfl

/-- Map characterization of `embedRawPoly`. -/
theorem embedRawPoly_eq_map (Y : List ℕ) (g : RawPoly) :
    embedRawPoly Y g = g.map fun t ↦ (embedRawMonom Y t.1, t.2) := rfl

/-- Strict order-preserving embedding of `RawMonom` and `RawPoly` along `Y.Pairwise (· < ·)`. -/
theorem embedRawPoly_spec {n : ℕ} {Y : List ℕ} (hY_sort : Y.Pairwise (· < ·))
    (hY_lt : ∀ y ∈ Y, y < n) :
    (∀ μ : RawMonom, RawMonom.WF Y.length μ →
      RawMonom.WF n (embedRawMonom Y μ) ∧
      (embedRawMonom Y μ).length = μ.length ∧
      (∀ x ∈ embedRawMonom Y μ, x ∈ Y) ∧
      rawToMonom n (embedRawMonom Y μ) =
        (rawToMonom Y.length μ).mapDomain
          (fun i : Fin Y.length ↦ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩)) ∧
    (∀ μ₁ μ₂ : RawMonom, RawMonom.WF Y.length μ₁ → RawMonom.WF Y.length μ₂ →
      rawMonomLt (embedRawMonom Y μ₁) (embedRawMonom Y μ₂) = rawMonomLt μ₁ μ₂) ∧
    (∀ g : RawPoly, RawPoly.WF Y.length g →
      RawPoly.WF n (embedRawPoly Y g) ∧
      rawToMvPoly n (embedRawPoly Y g) =
        rename (fun i : Fin Y.length ↦ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩)
          (rawToMvPoly Y.length g)) := by
  set r := Y.length
  let emb : Fin r → Fin n := fun i ↦ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩
  have hemb_mono : StrictMono emb := fun i j hij ↦
    List.pairwise_iff_getElem.1 hY_sort i.1 j.1 i.2 j.2 hij
  have hget : ∀ (i : ℕ) (hi : i < r), Y.getD i 0 = Y[i] := fun i hi ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hmon : ∀ μ : RawMonom, RawMonom.WF r μ →
      RawMonom.WF n (embedRawMonom Y μ) ∧ (embedRawMonom Y μ).length = μ.length ∧
      (∀ x ∈ embedRawMonom Y μ, x ∈ Y) ∧
      rawToMonom n (embedRawMonom Y μ) = (rawToMonom r μ).mapDomain emb := by
    intro μ hμ
    have hlt' : ∀ x ∈ embedRawMonom Y μ, x ∈ Y := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [hget i (hμ.2 i hi)]; exact List.getElem_mem (hμ.2 i hi)
    have hpw' : (embedRawMonom Y μ).Pairwise (· ≤ ·) := by
      rw [embedRawMonom, List.pairwise_map]
      have hpw := hμ.1; have hall := hμ.2
      clear hμ hlt'
      induction μ with
      | nil => exact .nil
      | cons a as ih =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.1 hpw
        have har : a < r := hall a List.mem_cons_self
        refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_,
          ih has (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))⟩
        have hbr : b < r := hall b (List.mem_cons_of_mem a hb)
        rw [hget a har, hget b hbr]
        exact hemb_mono.monotone (show (⟨a, har⟩ : Fin r) ≤ ⟨b, hbr⟩ from ha b hb)
    have hdom : rawToMonom n (embedRawMonom Y μ) = (rawToMonom r μ).mapDomain emb := by
      have hall := hμ.2; clear hμ hpw' hlt'
      induction μ with
      | nil => simp [embedRawMonom, rawToMonom_nil]
      | cons a as ih =>
        have har : a < r := hall a List.mem_cons_self
        have hy_lt : Y[a] < n := hY_lt _ (List.getElem_mem har)
        have hcons_e : embedRawMonom Y (a :: as) = Y[a] :: embedRawMonom Y as := by
          rw [embedRawMonom, List.map_cons, hget a har, ← embedRawMonom]
        rw [rawToMonom_cons_of_lt har as, hcons_e, rawToMonom_cons_of_lt hy_lt,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single,
          ih fun x hx ↦ hall x (List.mem_cons_of_mem a hx)]
    exact ⟨⟨hpw', fun x hx ↦ hY_lt x (hlt' x hx)⟩, List.length_map _, hlt', hdom⟩
  have hlt_eq : ∀ μ₁ μ₂ : RawMonom, RawMonom.WF r μ₁ → RawMonom.WF r μ₂ →
      rawMonomLt (embedRawMonom Y μ₁) (embedRawMonom Y μ₂) = rawMonomLt μ₁ μ₂ := by
    intro μ₁ μ₂ h₁ h₂
    refine rawMonomLt_map_of_strictMono fun a ha b hb ↦ ?_
    have ha1 := h₁.2 a ha; have hb1 := h₂.2 b hb
    rw [hget a ha1, hget b hb1]
    exact ⟨hemb_mono.lt_iff_lt (a := ⟨a, ha1⟩) (b := ⟨b, hb1⟩),
      hemb_mono.lt_iff_lt (a := ⟨b, hb1⟩) (b := ⟨a, ha1⟩)⟩
  refine ⟨hmon, hlt_eq, fun g hg ↦ ⟨⟨fun t ht ↦ ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact ⟨(hmon s.1 (hg.1 s hs).1).1, (hg.1 s hs).2⟩
  · rw [embedRawPoly, List.pairwise_map]
    have hall := hg.1; have hpw := hg.2; clear hg
    induction g with
    | nil => exact .nil
    | cons a as ih =>
      obtain ⟨ha, has⟩ := List.pairwise_cons.1 hpw
      refine List.pairwise_cons.2 ⟨fun b hb ↦ ?_,
        ih (fun t ht ↦ hall t (List.mem_cons_of_mem a ht)) has⟩
      rw [hlt_eq b.1 a.1 (hall b (List.mem_cons_of_mem a hb)).1 (hall a List.mem_cons_self).1]
      exact ha b hb
  · have hall := hg.1; clear hg
    induction g with
    | nil => simp [embedRawPoly, rawToMvPoly_nil]
    | cons t ts ih =>
      have ht_dom := (hmon t.1 (hall t List.mem_cons_self).1).2.2.2
      have hts := ih (fun s hs ↦ hall s (List.mem_cons_of_mem t hs))
      rw [embedRawPoly, List.map_cons, ← embedRawPoly, rawToMvPoly_cons, rawToMvPoly_cons,
        map_add, rename_monomial, ht_dom, hts]

/-- Indexed-point FGLM call for a fixed finite domain `D`: maps `idxPts : List (List ℕ)`
through `domList D` and runs `fglmRun r`. -/
@[expose]
noncomputable def fglmOnIdxPts (D : Finset ℚ) (inp : ℕ × List (List ℕ)) :
    List RawPoly × List RawMonom :=
  let dl := domList D
  fglmRun inp.1 (inp.2.map fun row ↦ row.map fun a ↦ dl.getD a 0)

/-- Evaluation of `fglmOnIdxPts` in terms of `fglmRun` and `domList D`. -/
theorem fglmOnIdxPts_eq_fglmRun (D : Finset ℚ) (inp : ℕ × List (List ℕ)) :
    fglmOnIdxPts D inp =
      fglmRun inp.1 (inp.2.map fun row ↦ row.map fun a ↦ (domList D).getD a 0) := rfl

/-- Encoding of `(r, idxPts : List (List ℕ))` and constant bound `fglmIdxBound m` whenever
`r ≤ m!`, `idxPts.length ≤ m`, and every row has length `r` with entries `< m`. -/
abbrev encFGLMIdx : (ℕ × List (List ℕ)) ↪ List Bool :=
  encPair encUnary (encList (encList encUnary))

/-- Constant encoded-length bound (depending ONLY on `m = D.card`, strictly independent of `n`!)
for all valid CPC FGLM inputs `(r, idxPts)`. -/
@[expose]
def fglmIdxBound (m : ℕ) : ℕ :=
  2 * m.factorial + 1 + m * (2 * (m.factorial * (2 * m + 1)) + 1)

/-- Encoded bit-length bound `(encFGLMIdx (r, idxPts)).length ≤ fglmIdxBound m`. -/
theorem length_encFGLMIdx_le_fglmIdxBound {m r : ℕ} {idxPts : List (List ℕ)}
    (hr : r ≤ m.factorial) (hlen : idxPts.length ≤ m)
    (hrows : ∀ row ∈ idxPts, row.length = r ∧ ∀ a ∈ row, a < m) :
    (encFGLMIdx (r, idxPts)).length ≤ fglmIdxBound m := by
  have hlist := length_encList_le (encList encUnary) idxPts (b := m.factorial * (2 * m + 1))
    fun row hrow ↦ by
      obtain ⟨hrl, hra⟩ := hrows row hrow
      have hb := length_encList_le encUnary row (b := m) fun a ha ↦ by
        simpa using (hra a ha).le
      exact hb.trans (Nat.mul_le_mul_right _ (hrl.trans_le hr))
  simp only [encFGLMIdx, length_encPair, encUnary_apply, List.length_replicate, fglmIdxBound]
  exact Nat.add_le_add (by omega) (hlist.trans (Nat.mul_le_mul_right _ hlen))

/-- Constant-time bounded lookup computing `fglmOnIdxPts D` identically on all CPC classes. -/
noncomputable def cpcFGLMLookup (D : Finset ℚ) : (ℕ × List (List ℕ)) → List RawPoly :=
  fun inp ↦ boundedEncLookup encFGLMIdx (fun x ↦ (fglmOnIdxPts D x).1) []
    (fglmIdxBound D.card) (encFGLMIdx inp)

/-- `cpcFGLMLookup D` is `ComputableInPolyTime` and equals `fglmRaw r pts` on every `(r, idxPts)`
with `r ≤ D.card.factorial`, `idxPts.length ≤ D.card`, and entries `< D.card`. -/
theorem cpcFGLMLookup_spec (D : Finset ℚ) :
    ComputableInPolyTime (cpcFGLMLookup D) encFGLMIdx (encList encRawPoly) ∧
      ∀ (r : ℕ) (idxPts : List (List ℕ)),
        r ≤ D.card.factorial → idxPts.length ≤ D.card →
        (∀ row ∈ idxPts, row.length = r ∧ ∀ a ∈ row, a < D.card) →
        cpcFGLMLookup D (r, idxPts) = (fglmOnIdxPts D (r, idxPts)).1 := by
  obtain ⟨hpoly, heq⟩ := boundedEncLookup_spec encFGLMIdx (encList encRawPoly)
    (fun x ↦ (fglmOnIdxPts D x).1) [] (fglmIdxBound D.card)
  have henc_id : ComputableInPolyTime (fun x : ℕ × List (List ℕ) ↦ encFGLMIdx x)
      encFGLMIdx encBits := ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact ⟨(hpoly.comp henc_id).of_enc_eq fun _ ↦ rfl,
    fun r idxPts hr hlen hrows ↦ heq _ (length_encFGLMIdx_le_fglmIdxBound hr hlen hrows)⟩

/-- Build the indexed point table `R_i ⊆ {0..m-1}^{|Y_i|}` of a CPC class `(xi, Y_i)`. -/
@[expose]
def cpcIdxPts (n m : ℕ) (net : RawNet) (xi Y : List ℕ) : List (List ℕ) :=
  let p₀ := xi.headD 0
  (netDomIndices n m net p₀).map fun a ↦ Y.map fun y ↦ netPermPartner n m net p₀ y a

/-- Map characterization of `cpcIdxPts`. -/
theorem cpcIdxPts_eq_map (n m : ℕ) (net : RawNet) (xi Y : List ℕ) :
    cpcIdxPts n m net xi Y =
      (netDomIndices n m net (xi.headD 0)).map
        fun a ↦ Y.map fun y ↦ netPermPartner n m net (xi.headD 0) y a := rfl

/-- Build the raw reduced monic `degLex` Gröbner basis `𝒢_i = G_i ++ S_i` of a single CPC class
`xi` (Algorithm 3 lines for §4.1 / Lemma 4.3). -/
@[expose]
noncomputable def cpcClassRawGB (D : Finset ℚ) (n : ℕ) (net : RawNet) (xi : List ℕ) :
    List RawPoly :=
  let m := D.card
  let sr := cpcColumnSplit n m net xi
  let subs := sr.1
  let Y := sr.2
  let locG := cpcFGLMLookup D (Y.length, cpcIdxPts n m net xi Y)
  let embG := locG.map (embedRawPoly Y)
  let linS := subs.map fun jr ↦ [([jr.1], (1 : ℚ)), ([jr.2], (-1 : ℚ))]
  embG ++ linS

/-- Append characterization `𝒢_i = G_i ++ S_i` of `cpcClassRawGB`. -/
theorem cpcClassRawGB_eq_append (D : Finset ℚ) (n : ℕ) (net : RawNet) (xi : List ℕ) :
    cpcClassRawGB D n net xi =
      let sr := cpcColumnSplit n D.card net xi
      (cpcFGLMLookup D (sr.2.length, cpcIdxPts n D.card net xi sr.2)).map (embedRawPoly sr.2) ++
        sr.1.map fun jr ↦ [([jr.1], (1 : ℚ)), ([jr.2], (-1 : ℚ))] := rfl

end BoundedFGLM

/-! ### Definition 4.4 (`def:DFL`) and Algorithm 3 (`alg:CalculatingGB`) -/

section Algorithm3

/-- **Definition 4.4(a)** (`def:DFL`, `main.tex:984`): the family `𝒟` of partial domain
polynomials `∏_{a ∈ D'} (X p - C a)` (`D' ⊆ D`, `p : Fin n`). -/
@[expose]
noncomputable def setD (D : Finset ℚ) (n : ℕ) : Set (MvPolynomial (Fin n) ℚ) :=
  {g | ∃ (p : Fin n) (D' : Finset ℚ), D' ⊆ D ∧ g = domainPoly D' p}

/-- **Definition 4.4(b)** (`def:DFL`, `main.tex:985`): the family `ℱ` of two-fan quadratics
`(X p - C a) * (X q - C b)` (`p < q`, `a ∈ D`, `b ∈ D`). -/
@[expose]
noncomputable def setF (D : Finset ℚ) (n : ℕ) : Set (MvPolynomial (Fin n) ℚ) :=
  {g | ∃ (p q : Fin n) (a b : ℚ), p < q ∧ a ∈ D ∧ b ∈ D ∧
    g = (X p - C a) * (X q - C b)}

/-- **Definition 4.4(c)** (`def:DFL`, `main.tex:986–988`): the family `ℒ` of monic linear
bijection polynomials `X p - C α * X q - C β` (`p < q`, `α ≠ 0`) arising from size-2 permutations
`{(a₁, b₁), (a₂, b₂)} ⊆ D × D`. -/
@[expose]
noncomputable def setL (D : Finset ℚ) (n : ℕ) : Set (MvPolynomial (Fin n) ℚ) :=
  {g | ∃ (p q : Fin n) (α β : ℚ), p < q ∧ α ≠ 0 ∧
    (∃ a₁ a₂ b₁ b₂ : ℚ, a₁ ∈ D ∧ a₂ ∈ D ∧ b₁ ∈ D ∧ b₂ ∈ D ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      a₁ = α * b₁ + β ∧ a₂ = α * b₂ + β) ∧
    g = X p - C α * X q - C β}

/-- Membership characterization for `setL D n`. -/
theorem mem_setL_iff {D : Finset ℚ} {n : ℕ} {g : MvPolynomial (Fin n) ℚ} :
    g ∈ setL D n ↔
      ∃ (p q : Fin n) (α β : ℚ), p < q ∧ α ≠ 0 ∧
        (∃ a₁ a₂ b₁ b₂ : ℚ, a₁ ∈ D ∧ a₂ ∈ D ∧ b₁ ∈ D ∧ b₂ ∈ D ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
          a₁ = α * b₁ + β ∧ a₂ = α * b₂ + β) ∧
        g = X p - C α * X q - C β := Iff.rfl

/-- Canonical raw monic univariate domain polynomial `∏_{a ∈ as} (X p - C a)`. -/
@[expose]
def rawDomainPoly (p : ℕ) (as : List ℚ) : RawPoly :=
  as.foldl
    (fun cur a ↦ rawPolySub (rawPolyMonomMul 1 [p] cur) (rawPolySmul a cur))
    [([], 1)]

/-- Base case `rawDomainPoly p [] = [([], 1)]`. -/
theorem rawDomainPoly_nil (p : ℕ) : rawDomainPoly p [] = [([], 1)] := rfl

/-- Step equation `rawDomainPoly p (rs ++ [a])`. -/
theorem rawDomainPoly_append_singleton (p : ℕ) (rs : List ℚ) (a : ℚ) :
    rawDomainPoly p (rs ++ [a]) =
      rawPolySub (rawPolyMonomMul 1 [p] (rawDomainPoly p rs)) (rawPolySmul a (rawDomainPoly p rs))
        :=
  by simp [rawDomainPoly]

/-- Canonical raw two-fan quadratic `(X p - C a) * (X q - C b)` for `p < q`. -/
@[expose]
def rawTwoFanPoly (p q : ℕ) (a b : ℚ) : RawPoly :=
  rawPolySub
    (rawPolySub (rawPolyMonom [p, q] 1) (rawPolyAdd (rawPolyMonom [p] b) (rawPolyMonom [q] a)))
    (rawPolyConst (-(a * b)))

/-- Canonical raw linear bijection polynomial `X j - C α * X r - C β` for `j < r` mapping
`r = b₁ ↦ j = a₁` and `r = b₂ ↦ j = a₂` (`b₁ ≠ b₂`). -/
@[expose]
def rawLinePoly (j r : ℕ) (a₁ b₁ a₂ b₂ : ℚ) : RawPoly :=
  let α : ℚ := (a₂ - a₁) / (b₂ - b₁)
  let β : ℚ := a₁ - α * b₁
  rawPolySub (rawPolySub (rawPolyMonom [j] 1) (rawPolyMonom [r] α)) (rawPolyConst β)

/-- Subtraction expression for `rawLinePoly`. -/
theorem rawLinePoly_eq_sub (j r : ℕ) (a₁ b₁ a₂ b₂ : ℚ) :
    rawLinePoly j r a₁ b₁ a₂ b₂ =
      let α : ℚ := (a₂ - a₁) / (b₂ - b₁)
      let β : ℚ := a₁ - α * b₁
      rawPolySub (rawPolySub (rawPolyMonom [j] 1) (rawPolyMonom [r] α)) (rawPolyConst β) := rfl

/-- Build the raw generators of a size-2 bijection class `e : List ℕ` (nonempty, sorted ascending):
representative `r = e.getLastD 0` gets `rawDomainPoly r [b₁, b₂] ∈ 𝒟`, and each `j ∈ e \ {r}`
(`j < r`) gets `rawLinePoly j r a₁ b₁ a₂ b₂ ∈ ℒ`. -/
@[expose]
def size2ClassRawGB (dl : List ℚ) (n m : ℕ) (net : RawNet) (e : List ℕ) : List RawPoly :=
  let r := e.getLastD 0
  let sr := netDomIndices n m net r
  let b₁i := sr.getD 0 0
  let b₂i := sr.getD 1 0
  let b₁ := dl.getD b₁i 0
  let b₂ := dl.getD b₂i 0
  let domR := rawDomainPoly r [b₁, b₂]
  let lines := (e.filter fun j ↦ decide (j ≠ r)).map fun j ↦
    let a₁ := dl.getD (netPermPartner n m net r j b₁i) 0
    let a₂ := dl.getD (netPermPartner n m net r j b₂i) 0
    rawLinePoly j r a₁ b₁ a₂ b₂
  domR :: lines

/-- Cons characterization of `size2ClassRawGB`. -/
theorem size2ClassRawGB_eq_cons (dl : List ℚ) (n m : ℕ) (net : RawNet) (e : List ℕ) :
    size2ClassRawGB dl n m net e =
      let r := e.getLastD 0
      let sr := netDomIndices n m net r
      let b₁i := sr.getD 0 0
      let b₂i := sr.getD 1 0
      let b₁ := dl.getD b₁i 0
      let b₂ := dl.getD b₂i 0
      rawDomainPoly r [b₁, b₂] ::
        ((e.filter fun j ↦ decide (j ≠ r)).map fun j ↦
          rawLinePoly j r (dl.getD (netPermPartner n m net r j b₁i) 0) b₁
            (dl.getD (netPermPartner n m net r j b₂i) 0) b₂) := rfl

/-- Cross-class two-fan generators between two representative lists `Y₁, Y₂` (disjoint): for each
`y ∈ Y₁` and `z ∈ Y₂`, if `V_{y, z}` is not complete and `netFindTwoFan n m net y z = some (ai, bi)`
emit `(X (min y z) - C c₁) * (X (max y z) - C c₂) ∈ ℱ`. -/
@[expose]
def crossTwoFanRawGB (dl : List ℚ) (n m : ℕ) (net : RawNet) (Y₁ Y₂ : List ℕ) : List RawPoly :=
  Y₁.flatMap fun y ↦
    Y₂.filterMap fun z ↦
      if netIsComplete n m net y z then none
      else
        match netFindTwoFan n m net y z with
        | none => none
        | some ab =>
            let a := dl.getD ab.1 0
            let b := dl.getD ab.2 0
            if y < z then some (rawTwoFanPoly y z a b)
            else if z < y then some (rawTwoFanPoly z y b a)
            else none

/-- FlatMap-filterMap characterization of `crossTwoFanRawGB`. -/
theorem crossTwoFanRawGB_eq_flatMap (dl : List ℚ) (n m : ℕ) (net : RawNet) (Y₁ Y₂ : List ℕ) :
    crossTwoFanRawGB dl n m net Y₁ Y₂ =
      Y₁.flatMap fun y ↦
        Y₂.filterMap fun z ↦
          if netIsComplete n m net y z then none
          else
            match netFindTwoFan n m net y z with
            | none => none
            | some ab =>
                let a := dl.getD ab.1 0
                let b := dl.getD ab.2 0
                if y < z then some (rawTwoFanPoly y z a b)
                else if z < y then some (rawTwoFanPoly z y b a)
                else none := rfl

/-- **Algorithm 3** (`alg:CalculatingGB`, `main.tex:1028–1084`): full raw `degLex` Gröbner basis of
`C.combinatorialIdeal` for a dual-discriminator-closed language `Γ : Language D`! -/
@[expose]
noncomputable def dualDiscRawGB (D : Finset ℚ) (tbl : LangProjTable) (ri : RawInstance) :
    List RawPoly :=
  let n := ri.1
  let m := D.card
  let dl := domList D
  if rawHasEmptyRel tbl ri then [[([], 1)]]
  else if n = 0 then []
  else if m = 0 then [[([], 1)]]
  else
    let net := stabilizePC m tbl ri
    if netHasEmptyDom n m net then [[([], 1)]]
    else
      -- 1. Singleton variables (`|S_p| = 1`): `X p - C a_p`
      let singG : List RawPoly := (singletonRawVars n m net).map fun pa ↦
        rawDomainPoly pa.1 [dl.getD pa.2 0]
      -- 2. Size-2 bijection classes (`|S_p| = 2`): `domR :: lines` and rep list `[r_E]`
      let s2Cls := size2RawClasses n m net
      let s2G : List RawPoly := s2Cls.flatMap (size2ClassRawGB dl n m net)
      let s2Reps : List (List ℕ) := s2Cls.map fun e ↦ [e.getLastD 0]
      -- 3. CPC classes (`|S_p| ≥ 3`): `𝒢_i = G_i ++ S_i` and rep lists `Y_i` (`|Y_i| ≤ |D|!`)
      let cpcCls := cpcRawClasses n m net
      let cpcG : List RawPoly := cpcCls.flatMap (cpcClassRawGB D n net)
      let cpcReps : List (List ℕ) := cpcCls.map fun xi ↦ (cpcColumnSplit n m net xi).2
      -- 4. Cross-class two-fans between all unordered pairs `idx₁ < idx₂` of multi-valued classes!
      let allReps : List (List ℕ) := s2Reps ++ cpcReps
      let fanG : List RawPoly :=
        (List.range allReps.length).flatMap fun i ↦
          ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
            crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
      canonRawBasis (singG ++ s2G ++ cpcG ++ fanG)

/-- Conditional characterization of `dualDiscRawGB`. -/
theorem dualDiscRawGB_eq_ite (D : Finset ℚ) (tbl : LangProjTable) (ri : RawInstance) :
    dualDiscRawGB D tbl ri =
      let n := ri.1
      let m := D.card
      let dl := domList D
      if rawHasEmptyRel tbl ri then [[([], 1)]]
      else if n = 0 then []
      else if m = 0 then [[([], 1)]]
      else
        let net := stabilizePC m tbl ri
        if netHasEmptyDom n m net then [[([], 1)]]
        else
          let singG : List RawPoly := (singletonRawVars n m net).map fun pa ↦
            rawDomainPoly pa.1 [dl.getD pa.2 0]
          let s2Cls := size2RawClasses n m net
          let s2G : List RawPoly := s2Cls.flatMap (size2ClassRawGB dl n m net)
          let s2Reps : List (List ℕ) := s2Cls.map fun e ↦ [e.getLastD 0]
          let cpcCls := cpcRawClasses n m net
          let cpcG : List RawPoly := cpcCls.flatMap (cpcClassRawGB D n net)
          let cpcReps : List (List ℕ) := cpcCls.map fun xi ↦ (cpcColumnSplit n m net xi).2
          let allReps : List (List ℕ) := s2Reps ++ cpcReps
          let fanG : List RawPoly :=
            (List.range allReps.length).flatMap fun i ↦
              ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
                crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
          canonRawBasis (singG ++ s2G ++ cpcG ++ fanG) := rfl

/-- The `degLex` Gröbner basis `𝒢 ⊆ ℚ[Fin C.numVars]` of degree `≤ D.card.factorial` computed by
Algorithm 3 for a dual-discriminator-closed language `Γ : Language D` and instance `C`. -/
@[expose]
noncomputable def dualDiscGB {D : Finset ℚ} (Γ : Language D) (C : Instance Γ) :
    Finset (MvPolynomial (Fin C.numVars) ℚ) :=
  ((dualDiscRawGB D (langProjTable Γ) (instanceToRaw Γ C)).map
    (rawToMvPoly C.numVars)).toFinset

/-- Finset characterization of `dualDiscGB`. -/
theorem dualDiscGB_eq_toFinset {D : Finset ℚ} (Γ : Language D) (C : Instance Γ) :
    dualDiscGB Γ C =
      ((dualDiscRawGB D (langProjTable Γ) (instanceToRaw Γ C)).map
        (rawToMvPoly C.numVars)).toFinset := rfl

/-- Raw union `⋃_i 𝒢_i` of all CPC Gröbner bases (Lemma 4.3). -/
@[expose]
noncomputable def allCPCRawGB (D : Finset ℚ) (tbl : LangProjTable) (ri : RawInstance) :
    List RawPoly :=
  let n := ri.1
  let net := stabilizePC D.card tbl ri
  if netHasEmptyDom n D.card net then []
  else canonRawBasis ((cpcRawClasses n D.card net).flatMap (cpcClassRawGB D n net))

/-- Conditional characterization of `allCPCRawGB`. -/
theorem allCPCRawGB_eq_ite (D : Finset ℚ) (tbl : LangProjTable) (ri : RawInstance) :
    allCPCRawGB D tbl ri =
      let n := ri.1
      let net := stabilizePC D.card tbl ri
      if netHasEmptyDom n D.card net then []
      else canonRawBasis ((cpcRawClasses n D.card net).flatMap (cpcClassRawGB D n net)) := rfl

/-- Typed Gröbner basis `𝒢_i = G_i ∪ S_i` of the `i`-th chained permutation constraint ideal
`I_{CPC_i} = vanishingIdeal ℚ {φ' | ∃ φ ∈ C.solutions, ∀ p ∈ X_i, φ' p = φ p}` (Lemma 4.3). -/
@[expose]
noncomputable def cpcClassGBList {D : Finset ℚ} {Γ : Language D} (C : Instance Γ) :
    List (Finset (MvPolynomial (Fin C.numVars) ℚ)) :=
  let n := C.numVars
  let net := stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)
  (cpcRawClasses n D.card net).map fun xi ↦
    ((cpcClassRawGB D n net xi).map (rawToMvPoly n)).toFinset

/-- The chained permutation constraint ideal `I_{CPC_i} ⊆ ℚ[Fin C.numVars]` generated by polynomials
in variables `X_i` vanishing on the projection of `C.solutions` onto `X_i` (Section 4.1). -/
@[expose]
noncomputable def cpcClassIdeal {D : Finset ℚ} {Γ : Language D} (C : Instance Γ)
    (X : Finset (Fin C.numVars)) : Ideal (MvPolynomial (Fin C.numVars) ℚ) :=
  vanishingIdeal ℚ {w : Fin C.numVars → ℚ | ∃ φ ∈ C.solutions, ∀ p ∈ X, w p = (φ p : ℚ)}

end Algorithm3

end Papers.arxiv_2410_22102

