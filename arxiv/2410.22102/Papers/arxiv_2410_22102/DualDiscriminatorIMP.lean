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

public import Papers.arxiv_2410_22102.DualDiscriminatorCertSpec

/-!
# Corollary 1.4 (`thm:corollary_dualdisc`) and Dual Discriminator Non-Vacuity Witness

This module completes the soundness and completeness proof of the polynomial-time bounded-degree
ideal membership proof finder `dualDiscProveMembership` for `IMP_d(Γ)` over any finite domain
`D : Finset ℚ` and any constraint language `Γ : Language D` closed under the dual discriminator
polymorphism, derives Corollary 1.4 (`thm_corollary_dualdisc`), and verifies an unconditional
non-degenerate ternary-domain witness jointly exercising Theorems 1.3 and 4.6 and Corollary 1.4.

## Main results

* `Papers.arxiv_2410_22102.dualDiscProveMembership_spec`: exact soundness and completeness
  producing `IsGroebnerMembershipProof` (and hence `IsMembershipProof` of degree `≤ d`) iff
  `inp ∈ IMPd Γ d`.
* `Papers.arxiv_2410_22102.thm_corollary_dualdisc`: Corollary 1.4 (`thm:corollary_dualdisc`) —
  ideal membership proofs for `IMP_d(Γ)` are computable in polynomial time, and `IMPd Γ d ∈ P`.
* `Papers.arxiv_2410_22102.dualDiscriminator_headline_nonvacuity`: unconditional non-degenerate
  4-variable witness over `D = {0, 1, 2}` at `d = 2` with `|Sol(C)| ≥ 3`, exercising both a
  positive quadratic member and a negative polynomial.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open Cslib.Complexity Turing.MultiTapeTM

section CorollaryAndSpec

private theorem getLastD_eq_getLast_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton _ _ _ => simp

private theorem list_sum_map_add {R α : Type*} [AddCommMonoid R] (l : List α)
    (f g : α → R) : (l.map f).sum + (l.map g).sum = (l.map fun x ↦ f x + g x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

private theorem degLex_add_le_add_left {n : ℕ} {α β : Fin n →₀ ℕ} (γ : Fin n →₀ ℕ)
    (h : _root_.MonomialOrder.degLex.toSyn α ≤ _root_.MonomialOrder.degLex.toSyn β) :
    _root_.MonomialOrder.degLex.toSyn (γ + α) ≤ _root_.MonomialOrder.degLex.toSyn (γ + β) := by
  rw [map_add, map_add]; exact add_le_add_right h _

private theorem ite_true_eq {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private theorem ite_false_eq {α : Type*} {p : Prop} [Decidable p] {a b b' : α}
    (hp : ¬ p) (hb : b = b') : (if p then a else b) = b' := by
  cases ‹Decidable p› with
  | isFalse _ => exact hb
  | isTrue h => exact absurd h hp

private theorem buildQuadG_spec {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (C : Instance Γ)
    (hno_emp : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = false)
    (hn0 : C.numVars ≠ 0) (hm0 : D.card ≠ 0)
    (hne_b : netHasEmptyDom C.numVars D.card
      (stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)) = false) :
    let n := C.numVars; let m := D.card
    let net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
    let quadG := buildQuadG (domList D) n m net
    let repVars := repVarSet n m net
    (∀ g ∈ quadG, RawPoly.WF n g ∧ rawToMvPoly n g ∈ dualDiscGB Γ C ∧
      ∃ q tl, g = (q, 1) :: tl ∧ q.length = 2 ∧
        ∀ s ∈ tl, s.1.length ≤ 1 ∧ ∀ u ∈ s.1, u ∈ repVars) ∧
    (∀ τ : RawMonom, RawMonom.WF n τ → (∀ u ∈ τ, u ∈ repVars) →
      (∀ xi ∈ cpcRawClasses n m net,
        ∀ gl ∈ cpcFGLMLookup D ((cpcColumnSplit n m net xi).2.length,
            cpcIdxPts n m net xi (cpcColumnSplit n m net xi).2),
          ¬ rawToMonom n (embedRawMonom (cpcColumnSplit n m net xi).2 (gl.headD ([], 0)).1) ≤
            rawToMonom n τ) →
      (quadG.find? fun g ↦ (rawMonomDiv τ (g.headD ([], 0)).1).isSome) = none →
      ∀ gf ∈ dualDiscGB Γ C, gf ≠ 0 →
        ¬ _root_.MonomialOrder.degLex.degree gf ≤ rawToMonom n τ) := by
  let n := C.numVars; let m := D.card; set dl := domList D; set G := dualDiscGB Γ C
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  set s2Cls := size2RawClasses n m net
  set cpcCls := cpcRawClasses n m net
  set repVars := repVarSet n m net
  set quadG := buildQuadG dl n m net
  obtain ⟨hGe, hraw_mem⟩ := buildRawAllGB_wf_and_eq hΓ C hno_emp hn0 hm0 hne_b
  obtain ⟨_, hpc, hdom_eq, _, _⟩ := (stabilizePC_exact hΓ C (Or.inr hno_emp)).2.2 hne_b
  have hdom_ne : ∀ p : Fin n, (netDom n net p).Nonempty := fun p ↦ (hdom_eq p).1
  obtain ⟨hs2_wf, _, hs2_disj, _⟩ := buildPermClasses_spec 2 2 hpc hdom_ne
  obtain ⟨hcpc_wf, _, hcpc_disj, hcpc_iff⟩ := buildPermClasses_spec 3 0 hpc hdom_ne
  have hlinTbl := (buildLinSubTable_spec hΓ C hno_emp hn0 hm0 hne_b).1
  have hq1 : ∀ g ∈ quadG, RawPoly.WF n g ∧ rawToMvPoly n g ∈ G ∧
      ∃ q tl, g = (q, 1) :: tl ∧ q.length = 2 ∧
        ∀ s ∈ tl, s.1.length ≤ 1 ∧ ∀ u ∈ s.1, u ∈ repVars := by
    intro g hg
    rcases List.mem_append.1 hg with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
      set r := e.getLastD 0
      obtain ⟨hene, _, hein⟩ := hs2_wf e he
      have hrn := (hein r
        (by rw [show r = e.getLast hene from getLastD_eq_getLast_of_ne_nil hene]
            exact List.getLast_mem hene)).1
      set b1 := dl.getD ((netDomIndices n m net r).getD 0 0) 0
      set b2 := dl.getD ((netDomIndices n m net r).getD 1 0) 0
      have hg_all : rawDomainPoly r [b1, b2] ∈ buildRawAllGB D n net := List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨e, he, List.mem_cons_self⟩)))
      obtain ⟨hw, hmv, ⟨tl, hcons⟩, _⟩ := rawDomainPoly_spec hrn [b1, b2]
      have hr_rep : r ∈ repVars :=
        ⟨[r], List.mem_append_left _ (List.mem_map_of_mem he), by simp⟩
      refine ⟨hw, (hraw_mem _ hg_all).2, [r, r], tl, hcons, rfl, fun s hs ↦ ?_⟩
      have hpw := List.pairwise_cons.1 (hcons ▸ hw.2)
      have hsw := (hcons ▸ hw).1 s (List.mem_cons_of_mem _ hs)
      have hnz : (rawToMvPoly n (rawDomainPoly r [b1, b2])).coeff (rawToMonom n s.1) ≠ 0 := by
        rw [← rawPolyCoeff_spec hw hsw.1,
          (rawPolyCoeff_of_mem hw (hcons ▸ List.mem_cons_of_mem _ hs)).1]
        exact hsw.2
      have hsub_r : ∀ u ∈ s.1, u = r := fun u hu ↦ by
        by_contra hur
        have hun := hsw.1.2 u hu
        have hupos : rawToMonom n s.1 ⟨u, hun⟩ ≠ 0 := by
          rw [rawToMonom_apply]; exact Nat.ne_of_gt (List.count_pos_iff.2 hu)
        have hmv_exp : rawToMvPoly n (rawDomainPoly r [b1, b2]) =
            monomial (Finsupp.single ⟨r, hrn⟩ 2) 1 +
            MvPolynomial.C (-(b1 + b2)) * X ⟨r, hrn⟩ + MvPolynomial.C (b1 * b2) := by
          rw [hmv]
          have hxx : (X ⟨r, hrn⟩ : MvPolynomial (Fin n) ℚ) * X ⟨r, hrn⟩ =
              monomial (Finsupp.single ⟨r, hrn⟩ 2) 1 := by
            simp [X, monomial_mul_monomial, ← Finsupp.single_add]
          have hq_exp : ∀ (x : MvPolynomial (Fin n) ℚ) (u v : ℚ),
              ([u, v].map fun a ↦ x - MvPolynomial.C a).prod =
                x * x + MvPolynomial.C (-(u + v)) * x + MvPolynomial.C (u * v) :=
            fun x u v ↦ by simp [map_neg, map_add, map_mul]; ring
          exact (hq_exp (X ⟨r, hrn⟩) b1 b2).trans (by rw [hxx])
        rw [hmv_exp] at hnz
        have hne_f : (⟨r, hrn⟩ : Fin n) ≠ ⟨u, hun⟩ := fun he ↦ hur (congrArg Fin.val he.symm)
        have hne1 : Finsupp.single (⟨r, hrn⟩ : Fin n) 2 ≠ rawToMonom n s.1 := fun h ↦
          hupos (by rw [← h, Finsupp.single_eq_of_ne' hne_f])
        have hne2 : Finsupp.single (⟨r, hrn⟩ : Fin n) 1 ≠ rawToMonom n s.1 := fun h ↦
          hupos (by rw [← h, Finsupp.single_eq_of_ne' hne_f])
        have hne3 : (0 : Fin n →₀ ℕ) ≠ rawToMonom n s.1 := fun h ↦ hupos (by rw [← h]; rfl)
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_C_mul,
          coeff_X, coeff_C, hne1, hne2, hne3, ↓reduceIte, mul_zero, add_zero] at hnz
        exact hnz rfl
      have hlt : rawMonomLt s.1 [r, r] = true := hpw.1 s hs
      have hlen1 : s.1.length ≤ 1 := by
        by_contra hgt
        cases l1 : s.1 with
        | nil => simp [l1] at hgt
        | cons a rs => cases rs with
          | nil => simp [l1] at hgt
          | cons b rs2 => cases rs2 with
            | nil =>
              have hs_rr : s.1 = [r, r] := by
                rw [l1, hsub_r a (l1 ▸ List.mem_cons_self),
                  hsub_r b (l1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)]
              rw [hs_rr, rawMonomLt_irrefl] at hlt; cases hlt
            | cons _ _ => rw [l1, not_rawMonomLt_of_length_lt (by simp)] at hlt; cases hlt
      exact ⟨hlen1, fun u hu ↦ (hsub_r u hu) ▸ hr_rep⟩
    · have hg_all : g ∈ buildRawAllGB D n net := List.mem_append_right _ h2
      obtain ⟨hw, hgG⟩ := hraw_mem g hg_all
      set allReps := (s2Cls.map fun e ↦ [e.getLastD 0]) ++ (buildCPCBlks n m net).map Prod.fst
      simp only [List.mem_flatMap, List.mem_range, List.mem_filter,
        crossTwoFanRawGB_eq_flatMap, List.mem_filterMap] at h2
      obtain ⟨i, hi, j, ⟨hj, _⟩, y, hy, z, hz, hopt⟩ := h2
      have hrep_i : ∀ (k : ℕ) (hk : k < allReps.length),
          ∀ u ∈ allReps.getD k [], u < n ∧ u ∈ repVars := by
        intro k hk u hu
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hu
        have hmk : allReps[k] ∈ allReps := List.getElem_mem hk
        refine ⟨?_, ⟨allReps[k], hmk, hu⟩⟩
        rcases List.mem_append.1 hmk with hs | hc
        · obtain ⟨e, he, heq⟩ := List.mem_map.1 hs; rw [← heq, List.mem_singleton] at hu
          subst hu; obtain ⟨hene, _, hein⟩ := hs2_wf e he
          exact (hein _
            (by rw [getLastD_eq_getLast_of_ne_nil hene]; exact List.getLast_mem hene)).1
        · obtain ⟨pr, hpr, heq⟩ := List.mem_map.1 hc
          obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 hpr; rw [← heq] at hu
          exact ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.1 u hu).2
      obtain ⟨hyn, hyr⟩ := hrep_i i hi y hy; obtain ⟨hzn, hzr⟩ := hrep_i j hj z hz
      have htf_tail : ∀ {u v : ℕ} (huv : u < v) (hvn : v < n) (ur : u ∈ repVars)
          (vr : v ∈ repVars) (a b : ℚ),
          ∃ tl, rawTwoFanPoly u v a b = ([u, v], 1) :: tl ∧
            ∀ s ∈ tl, s.1.length ≤ 1 ∧ ∀ w ∈ s.1, w ∈ repVars := by
        intro u v huv hvn ur vr a b
        have hun := huv.trans hvn
        obtain ⟨hw', hmv', ⟨tl, hcons⟩, _⟩ := rawTwoFanPoly_spec huv hvn a b
        refine ⟨tl, hcons, fun s hs ↦ ?_⟩
        have hsw := (hcons ▸ hw').1 s (List.mem_cons_of_mem _ hs)
        have hnz : (rawToMvPoly n (rawTwoFanPoly u v a b)).coeff (rawToMonom n s.1) ≠ 0 := by
          rw [← rawPolyCoeff_spec hw' hsw.1,
            (rawPolyCoeff_of_mem hw' (hcons ▸ List.mem_cons_of_mem _ hs)).1]
          exact hsw.2
        have huv_m : monomial (rawToMonom n [u, v]) (1 : ℚ) = X ⟨u, hun⟩ * X ⟨v, hvn⟩ := by
          simp [rawToMonom_pair hun hvn, X, monomial_mul_monomial]
        have hexp : rawToMvPoly n (rawTwoFanPoly u v a b) =
            monomial (rawToMonom n [u, v]) 1 - MvPolynomial.C b * X ⟨u, hun⟩ -
            MvPolynomial.C a * X ⟨v, hvn⟩ + MvPolynomial.C (a * b) := by
          rw [hmv', huv_m]; simp [map_mul]; ring
        rw [hexp] at hnz
        have huv_wf : RawMonom.WF n [u, v] :=
          ⟨List.pairwise_cons.2 ⟨by simp [huv.le], List.pairwise_singleton _ _⟩,
            fun x hx ↦ (List.mem_cons.1 hx).elim (fun h ↦ h ▸ hun)
              (fun h ↦ (List.mem_singleton.1 h) ▸ hvn)⟩
        have hne0 : rawToMonom n [u, v] ≠ rawToMonom n s.1 := fun he ↦ by
          have h1 : s.1 = [u, v] := by
            rw [← monomToRaw_rawToMonom hsw.1, ← he, monomToRaw_rawToMonom huv_wf]
          have hlt := (List.pairwise_cons.1 (hcons ▸ hw'.2)).1 s hs
          rw [h1, rawMonomLt_irrefl] at hlt; cases hlt
        by_cases h1 : Finsupp.single (⟨u, hun⟩ : Fin n) 1 = rawToMonom n s.1
        · have hsu : s.1 = [u] := by
            rw [← monomToRaw_rawToMonom hsw.1, ← h1, ← rawToMonom_singleton hun,
              monomToRaw_rawToMonom ⟨List.pairwise_singleton _ _,
                fun x hx ↦ (List.mem_singleton.1 hx) ▸ hun⟩]
          rw [hsu]; exact ⟨le_rfl, fun w hw ↦ (List.mem_singleton.1 hw) ▸ ur⟩
        · by_cases h2 : Finsupp.single (⟨v, hvn⟩ : Fin n) 1 = rawToMonom n s.1
          · have hsv : s.1 = [v] := by
              rw [← monomToRaw_rawToMonom hsw.1, ← h2, ← rawToMonom_singleton hvn,
                monomToRaw_rawToMonom ⟨List.pairwise_singleton _ _,
                  fun x hx ↦ (List.mem_singleton.1 hx) ▸ hvn⟩]
            rw [hsv]; exact ⟨le_rfl, fun w hw ↦ (List.mem_singleton.1 hw) ▸ vr⟩
          · by_cases h3 : (0 : Fin n →₀ ℕ) = rawToMonom n s.1
            · have hs0 : s.1 = [] := by
                rw [← monomToRaw_rawToMonom hsw.1, ← h3, ← rawToMonom_nil n,
                  monomToRaw_rawToMonom ⟨.nil, by simp⟩]
              rw [hs0]; exact ⟨by simp, by simp⟩
            · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_monomial,
                coeff_C_mul, coeff_X, coeff_C, hne0, h1, h2, h3, ↓reduceIte, mul_zero, sub_zero,
                add_zero] at hnz
              exact (hnz rfl).elim
      cases hcomp : netIsComplete n m net y z <;> rw [hcomp] at hopt
      · simp only [Bool.false_eq_true, ↓reduceIte] at hopt
        cases hf : netFindTwoFan n m net y z with
        | none => rw [hf] at hopt; cases hopt
        | some ab =>
          rw [hf] at hopt; dsimp only at hopt
          by_cases h1 : y < z
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hopt
            obtain ⟨tl, hc, htl⟩ := htf_tail h1 hzn hyr hzr _ _
            exact ⟨hw, hgG, [y, z], tl, hopt.symm.trans hc, rfl, htl⟩
          · by_cases h2 : z < y
            · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hopt
              obtain ⟨tl, hc, htl⟩ := htf_tail h2 hyn hzr hyr _ _
              exact ⟨hw, hgG, [z, y], tl, hopt.symm.trans hc, rfl, htl⟩
            · simp [h1, h2] at hopt
      · simp only [↓reduceIte] at hopt; cases hopt
  refine ⟨hq1, fun τ hτ hτrep hτcpc hτq gf hgf _ hdiv ↦ ?_⟩
  have hgf' : gf ∈ ((buildRawAllGB D n net).map (rawToMvPoly n)).toFinset := hGe ▸ hgf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hgf')
  have hrep_of_lin : ∀ (j : ℕ) (hjn : j < n),
      Finsupp.single ⟨j, hjn⟩ 1 ≤ rawToMonom n τ → j ∈ repVars := fun j hjn hle ↦ by
    have h1 := hle ⟨j, hjn⟩
    rw [Finsupp.single_eq_same, rawToMonom_apply] at h1
    exact hτrep j (List.count_pos_iff.1 h1)
  have hrep_info : ∀ v ∈ repVars, 2 ≤ (netDomIndices n m net v).length ∧
      (∀ e ∈ s2Cls, v ∈ e → v = e.getLastD 0) ∧
      (∀ xi ∈ cpcCls, v ∈ xi → v ∈ (cpcColumnSplit n m net xi).2) := by
    rintro v ⟨Y, hY, hvY⟩
    rcases List.mem_append.1 hY with hs | hc
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
      rw [List.mem_singleton.1 hvY]
      obtain ⟨hene, _, hein⟩ := hs2_wf e he
      have hrm : e.getLastD 0 ∈ e := by
        rw [getLastD_eq_getLast_of_ne_nil hene]; exact List.getLast_mem hene
      have hsz : (netDomIndices n m net (e.getLastD 0)).length = 2 := by
        have h := (hein _ hrm).2; exact le_antisymm (h.2.resolve_left (by decide)) h.1
      refine ⟨by omega, fun e' he' hve' ↦ ?_, fun xi hxi hvx ↦ ?_⟩
      · by_cases hee : e = e'
        · rw [hee]
        · exfalso
          obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem he
          obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem he'
          have hij : i1 ≠ i2 := fun h ↦ by subst h; exact hee rfl
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact List.pairwise_iff_getElem.1 hs2_disj i1 i2 hi1 hi2 hlt _ hrm hve'
          · exact List.pairwise_iff_getElem.1 hs2_disj i2 i1 hi2 hi1 hgt _ hve' hrm
      · have h3 := ((hcpc_wf xi hxi).2.2 _ hvx).2.1
        change 3 ≤ (netDomIndices n m net (e.getLastD 0)).length at h3; omega
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hc
      obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 hpr
      have hvx := ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.1 v hvY).1
      have h3 : 3 ≤ (netDomIndices n m net v).length := ((hcpc_wf xi hxi).2.2 v hvx).2.1
      refine ⟨by omega, fun e he hve ↦ ?_, fun xi' hxi' hvx' ↦ ?_⟩
      · have h2 : (netDomIndices n m net v).length ≤ 2 :=
          ((hs2_wf e he).2.2 v hve).2.2.resolve_left (by decide)
        omega
      · by_cases hxx : xi = xi'
        · exact hxx ▸ hvY
        · exfalso
          obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hxi
          obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hxi'
          have hij : i1 ≠ i2 := fun h ↦ by subst h; exact hxx rfl
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact List.pairwise_iff_getElem.1 hcpc_disj i1 i2 hi1 hi2 hlt v hvx hvx'
          · exact List.pairwise_iff_getElem.1 hcpc_disj i2 i1 hi2 hi1 hgt v hvx' hvx
  have hnot_quad : ∀ g ∈ quadG,
      ¬ _root_.MonomialOrder.degLex.degree (rawToMvPoly n g) ≤ rawToMonom n τ :=
    fun g hgm hle ↦ by
      obtain ⟨hgw, _, q, tl, rfl, _, _⟩ := hq1 g hgm
      rw [(rawToMvPoly_cons_leading hgw).2.1] at hle
      have hsome := (rawMonomDiv_isSome_iff hτ (hgw.1 (q, 1) List.mem_cons_self).1).2 hle
      exact absurd hsome (List.find?_eq_none.1 hτq _ hgm)
  rcases List.mem_append.1 hg with h123 | h4
  · rcases List.mem_append.1 h123 with h12 | h3
    · rcases List.mem_append.1 h12 with h1 | h2
      · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.1 h1
        have hlin : (pa.1, (rawDomainPoly pa.1 [dl.getD pa.2 0],
            rawPolyConst (dl.getD pa.2 0))) ∈ buildLinSubTable dl n m net :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hpa))
        obtain ⟨hpn, _, _, _, _, hgd, _, _⟩ := hlinTbl _ hlin
        have hsz := (hrep_info pa.1 (hrep_of_lin pa.1 hpn (hgd ▸ hdiv))).1
        simp only [singletonRawVars_eq_map_filter, List.mem_map, List.mem_filter] at hpa
        obtain ⟨_, ⟨_, h1'⟩, rfl⟩ := hpa
        have h1e : (netDomIndices n m net _).length = 1 := of_decide_eq_true h1'
        dsimp only at hsz; omega
      · obtain ⟨e, he, hge⟩ := List.mem_flatMap.1 h2
        rcases List.mem_cons.1 hge with rfl | hgl
        · exact hnot_quad _ (List.mem_append_left _ (List.mem_map_of_mem he)) hdiv
        · obtain ⟨j, hjf, rfl⟩ := List.mem_map.1 hgl
          have hlin : (j, _) ∈ buildLinSubTable dl n m net :=
            List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.2 ⟨e, he, List.mem_map_of_mem hjf⟩))
          obtain ⟨hjn, _, _, _, _, hgd, _, _⟩ := hlinTbl _ hlin
          obtain ⟨hje, hjne⟩ := List.mem_filter.1 hjf
          exact of_decide_eq_true hjne
            ((hrep_info j (hrep_of_lin j hjn (hgd ▸ hdiv))).2.1 e he hje)
    · obtain ⟨xi, hxi, hgx⟩ := List.mem_flatMap.1 h3
      rcases List.mem_append.1 hgx with hemb | hlin
      · obtain ⟨gl, hgl, rfl⟩ := List.mem_map.1 hemb
        have hgw := (hraw_mem _ hg).1
        cases hglc : gl with
        | nil =>
          obtain ⟨_, _, hcons, _, _⟩ :=
            ((cpcClassRawGB_spec hΓ C hne_b hxi).2.2.2.2.2.2.2.1
              (embedRawPoly _ []) (hglc ▸ hgx)).2.1
          simp [embedRawPoly_nil] at hcons
        | cons hd tl =>
          have hgw' : RawPoly.WF n ((embedRawMonom _ hd.1, hd.2) :: embedRawPoly _ tl) :=
            hglc ▸ hgw
          rw [hglc] at hdiv
          change _root_.MonomialOrder.degLex.degree
            (rawToMvPoly n ((embedRawMonom _ hd.1, hd.2) :: embedRawPoly _ tl)) ≤ _ at hdiv
          rw [(rawToMvPoly_cons_leading hgw').2.1] at hdiv
          exact hτcpc xi hxi gl hgl (by simpa [hglc] using hdiv)
      · obtain ⟨⟨j, r⟩, hjr, rfl⟩ := List.mem_map.1 hlin
        have hlm : (j, _) ∈ buildLinSubTable dl n m net := List.mem_append_right _
          (List.mem_flatMap.2 ⟨xi, hxi, List.mem_map_of_mem hjr⟩)
        obtain ⟨hjn, _, _, _, _, hgd, _, _⟩ := hlinTbl _ hlm
        have hxi_lt : ∀ p ∈ xi, p < n := fun p hp ↦ ((hcpc_wf xi hxi).2.2 p hp).1
        obtain ⟨_, _, _, _, _, hcompl, hss, _, _⟩ :=
          cpcColumnSplit_card_le_factorial hpc (hcpc_wf xi hxi).1 (hcpc_wf xi hxi).2.1 hxi_lt
            fun p hp q hq ↦ (netIsPerm_iff hpc hdom_ne ⟨p, hxi_lt p hp⟩ ⟨q, hxi_lt q hq⟩).1
              ((hcpc_iff xi hxi p hp ⟨q, hxi_lt q hq⟩).1 hq)
        have hjx : j ∈ xi := (hss (j, r) hjr).1
        have hjY := (hrep_info j (hrep_of_lin j hjn (hgd ▸ hdiv))).2.2 xi hxi hjx
        exact (hcompl j hjx).1 hjY (List.mem_map.2 ⟨(j, r), hjr, rfl⟩)
  · exact hnot_quad g (List.mem_append_right _ h4) hdiv

/-- **Exact soundness and completeness of `dualDiscProveMembership`**:
1. If `inp ∈ IMPd Γ d`, returns `some cert` such that `rawToCert inp.inst.numVars cert` is both an
   `IsGroebnerMembershipProof` and a degree-`d` `IsMembershipProof` of `inp.poly` with respect to
   `dualDiscGB Γ inp.inst`.
2. If `inp ∉ IMPd Γ d`, returns `none`. -/
theorem dualDiscProveMembership_spec {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (d : ℕ) (inp : IMPdInput Γ d) :
    (∀ cert, dualDiscProveMembership Γ d inp = some cert →
      inp ∈ IMPd Γ d ∧
      (∀ e ∈ cert, RawPoly.WF inp.inst.numVars e.1 ∧ RawPoly.WF inp.inst.numVars e.2) ∧
      IsGroebnerMembershipProof inp.inst (dualDiscGB Γ inp.inst : Set _) inp.poly
        (rawToCert inp.inst.numVars cert) ∧
      IsMembershipProof inp.inst inp.poly (rawToCert inp.inst.numVars cert)) ∧
    (dualDiscProveMembership Γ d inp = none → inp ∉ IMPd Γ d) := by
  let C := inp.inst; let n := C.numVars; let f := inp.poly; set G := dualDiscGB Γ C
  set m := D.card; set dl := domList D; set tbl := langProjTable Γ
  set ri := instanceToRaw Γ C; set rf := mvPolyToRaw f
  have hrf_wf : RawPoly.WF n rf := mvPolyToRaw_wf f
  have hrf_mv : rawToMvPoly n rf = f := rawToMvPoly_mvPolyToRaw f
  have hrf_empty_iff : rf.isEmpty = true ↔ f = 0 := by
    rw [List.isEmpty_iff]
    refine ⟨fun h ↦ by rw [← hrf_mv, h, rawToMvPoly_nil], fun h ↦
      rawToMvPoly_injective hrf_wf ⟨by simp, .nil⟩ (by rw [hrf_mv, h, rawToMvPoly_nil])⟩
  obtain ⟨hGB, _⟩ := dualDiscGB_isGroebnerBasis hΓ C
  have hcert_in_ideal : ∀ cert : RawCert, RawCertValid G f cert →
      rawCertEval n cert ∈ C.combinatorialIdeal := fun cert hval ↦ by
    rw [rawCertEval_eq_sum_map]
    have haux : ∀ ls : RawCert, (∀ e ∈ ls, rawToMvPoly n e.2 ∈ G) →
        (ls.map fun e ↦ rawToMvPoly n e.1 * rawToMvPoly n e.2).sum ∈ C.combinatorialIdeal := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons e es ih =>
        intro hl; simp only [List.map_cons, List.sum_cons]
        exact C.combinatorialIdeal.add_mem
          (C.combinatorialIdeal.mul_mem_left _ (hGB.subset (hl e List.mem_cons_self)))
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    exact haux cert fun e he ↦ (hval e he).2.2.1
  have htd_eq : ∀ q : MvPolynomial (Fin n) ℚ,
      q.totalDegree = (_root_.MonomialOrder.degLex.degree q).degree := fun q ↦ by
    by_cases hq : q = 0
    · simp [hq]
    · apply le_antisymm
      · refine Finset.sup_le fun γ hγ ↦ ?_
        rw [Finsupp.sum, ← Finsupp.degree_apply]
        exact degree_le_of_degLex_le (_root_.MonomialOrder.degLex.le_degree hγ)
      · have hle := le_totalDegree (_root_.MonomialOrder.degLex.degree_mem_support hq)
        rwa [Finsupp.sum, ← Finsupp.degree_apply] at hle
  have hfinish : ∀ cert : RawCert, (f = 0 → cert = []) → RawCertValid G f cert →
      f = rawCertEval n cert →
      inp ∈ IMPd Γ d ∧
      (∀ e ∈ cert, RawPoly.WF n e.1 ∧ RawPoly.WF n e.2) ∧
      IsGroebnerMembershipProof C (G : Set _) f (rawToCert n cert) ∧
      IsMembershipProof C f (rawToCert n cert) := by
    intro cert hf0c hval hfeq
    have hmp : IsMembershipProof C f (rawToCert n cert) := by
      refine ⟨by simpa [rawToCert_eq_map, rawCertEval_eq_sum_map, List.map_map,
        Function.comp_def] using hfeq,
        fun p hpm ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hpm
      have hf0 : f ≠ 0 := fun h ↦ by rw [hf0c h] at he; cases he
      obtain ⟨_, _, heG, h1nz, h2nz, hsyn⟩ := hval e he
      have htd_le : (rawToMvPoly n e.1 * rawToMvPoly n e.2).totalDegree ≤ f.totalDegree := by
        rw [htd_eq, htd_eq f]; exact degree_le_of_degLex_le (hsyn hf0)
      refine ⟨hGB.subset heG, htd_le, fun _ _ ↦ ?_⟩
      rwa [htd_eq, _root_.MonomialOrder.degLex.degree_mul h1nz h2nz, map_add,
        ← htd_eq, ← htd_eq] at htd_le
    have hgbp : IsGroebnerMembershipProof C (G : Set _) f (rawToCert n cert) := by
      refine ⟨hmp, fun p hpm ↦ ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hpm
      have hf0 : f ≠ 0 := fun h ↦ by rw [hf0c h] at he; cases he
      obtain ⟨_, _, heG, h1nz, h2nz, hsyn⟩ := hval e he
      refine ⟨heG, fun _ _ ↦ ?_⟩
      have hs := hsyn hf0
      rwa [_root_.MonomialOrder.degLex.degree_mul h1nz h2nz, map_add, add_comm] at hs
    exact ⟨mem_impd_iff.2 hmp.mem_combinatorialIdeal,
      fun e he ↦ ⟨(hval e he).1, (hval e he).2.1⟩, hgbp, hmp⟩
  have hunsat : dualDiscRawGB D tbl ri = [[([], (1 : ℚ))]] →
      dualDiscProveMembership Γ d inp =
        (if rf.isEmpty then some [] else some [(rf, [([], 1)])]) →
      (∀ cert, dualDiscProveMembership Γ d inp = some cert →
        inp ∈ IMPd Γ d ∧
        (∀ e ∈ cert, RawPoly.WF n e.1 ∧ RawPoly.WF n e.2) ∧
        IsGroebnerMembershipProof C (G : Set _) f (rawToCert n cert) ∧
        IsMembershipProof C f (rawToCert n cert)) ∧
      (dualDiscProveMembership Γ d inp = none → inp ∉ IMPd Γ d) := by
    intro hG1 heq_out; rw [heq_out]
    have h1G : rawToMvPoly n ([([], (1 : ℚ))] : RawPoly) ∈ G := by
      change _ ∈ ((dualDiscRawGB D tbl ri).map (rawToMvPoly n)).toFinset
      rw [hG1]; simp
    have h1mv : rawToMvPoly n ([([], (1 : ℚ))] : RawPoly) = 1 := rawToMvPoly_const_one n
    by_cases hemp : rf.isEmpty = true
    · simp only [hemp, ↓reduceIte, Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, and_true]
      rintro _ rfl
      exact hfinish [] (fun _ ↦ rfl) (rawCertValid_nil G f)
        (by simp [hrf_empty_iff.1 hemp, rawCertEval_nil])
    · have hfnz : f ≠ 0 := mt hrf_empty_iff.2 hemp
      simp only [Bool.eq_false_iff.2 hemp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        reduceCtorEq, IsEmpty.forall_iff, and_true]
      rintro _ rfl
      refine hfinish [(rf, [([], 1)])] (fun h ↦ absurd h hfnz) (fun e he ↦ ?_)
        (by simp [rawCertEval_singleton, hrf_mv, h1mv])
      rw [List.mem_singleton.1 he]
      exact ⟨hrf_wf,
        ⟨fun u hu ↦ by rw [List.mem_singleton.1 hu]; exact ⟨⟨.nil, by simp⟩, one_ne_zero⟩,
          List.pairwise_singleton _ _⟩, h1G,
        hrf_mv.symm ▸ hfnz, h1mv.symm ▸ one_ne_zero, fun _ ↦ by rw [hrf_mv, h1mv, mul_one]⟩
  have hpm_def : dualDiscProveMembership Γ d inp = dualDiscProveRaw D d tbl (ri, rf) := rfl
  by_cases hemp0 : rawHasEmptyRel tbl ri = true
  · exact hunsat (ite_true_eq hemp0) (hpm_def.trans (ite_true_eq hemp0))
  have hno_emp : rawHasEmptyRel tbl ri = false := Bool.eq_false_iff.2 hemp0
  by_cases hn0 : n = 0
  · have hout : dualDiscProveMembership Γ d inp = if rf.isEmpty then some [] else none :=
      hpm_def.trans (ite_false_eq hemp0 (ite_true_eq hn0))
    rw [hout]
    by_cases hemp : rf.isEmpty = true
    · simp only [hemp, ↓reduceIte, Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, and_true]
      rintro _ rfl
      exact hfinish [] (fun _ ↦ rfl) (rawCertValid_nil G f)
        (by simp [hrf_empty_iff.1 hemp, rawCertEval_nil])
    · simp only [Bool.eq_false_iff.2 hemp, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        false_implies, implies_true, true_and, forall_const]
      intro hmem
      have hfnz : f ≠ 0 := mt hrf_empty_iff.2 hemp
      have hfin0 : ∀ i : Fin n, False := fun i ↦ Nat.not_lt_zero i.1 (hn0 ▸ i.2)
      let φ0 : Fin n → D := fun i ↦ (hfin0 i).elim
      have hsol0 : φ0 ∈ C.solutions := by
        rw [Instance.mem_solutions_iff]; intro c hc
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2
          fun he ↦ hemp0 ((rawHasEmptyRel_iff C).2 ⟨c, hc, he⟩)
        change (fun i ↦ φ0 (c.scope i)) ∈ c.rel.tuples
        rwa [show (fun i ↦ φ0 (c.scope i)) = t from funext fun j ↦ (hfin0 (c.scope j)).elim]
      have hconst : f = MvPolynomial.C (f.coeff 0) := by
        ext γ; obtain rfl : γ = 0 := Finsupp.ext fun i ↦ (hfin0 i).elim; simp
      have h0 : eval (fun i ↦ (φ0 i : ℚ)) f = 0 :=
        Instance.mem_combinatorialIdeal_iff.1 (mem_impd_iff.1 hmem) φ0 hsol0
      rw [hconst, eval_C] at h0; exact hfnz (by rw [hconst, h0, map_zero])
  by_cases hm0 : m = 0
  · exact hunsat (ite_false_eq hemp0 (ite_false_eq hn0 (ite_true_eq hm0)))
      (hpm_def.trans (ite_false_eq hemp0 (ite_false_eq hn0 (ite_true_eq hm0))))
  set net := stabilizePC m tbl ri
  cases hne_b : netHasEmptyDom n m net with
  | true =>
    exact hunsat (ite_false_eq hemp0 (ite_false_eq hn0 (ite_false_eq hm0 (ite_true_eq hne_b))))
      (hpm_def.trans (ite_false_eq hemp0 (ite_false_eq hn0 (ite_false_eq hm0 (ite_true_eq hne_b)))))
  | false =>
    set cpcBlks := buildCPCBlks n m net
    set quadG := buildQuadG dl n m net
    set repVars := repVarSet n m net
    have hstage1 := stage1_elim_spec hΓ d inp hno_emp hn0 hm0 hne_b
    have hquadG := buildQuadG_spec hΓ C hno_emp hn0 hm0 hne_b
    let IrredG : RawMonom → Prop := fun μ ↦
      ∀ g ∈ G, g ≠ 0 → ¬ _root_.MonomialOrder.degLex.degree g ≤ rawToMonom n μ
    have hsplit_deg : ∀ (p : RawPoly) (deg : ℕ), (∀ t ∈ p, t.1.length ≤ deg) →
        rawToMvPoly n p = rawToMvPoly n (p.filter fun t ↦ t.1.length == deg) +
          rawToMvPoly n (p.filter fun t ↦ decide (t.1.length < deg)) := by
      intro p deg hle; induction p with
      | nil => simp [rawToMvPoly_nil]
      | cons t ts ih =>
        have ht := hle t List.mem_cons_self
        have hts := ih fun s hs ↦ hle s (List.mem_cons_of_mem _ hs)
        have hce : ∀ a (as : RawPoly),
            rawToMvPoly n (a :: as) = monomial (rawToMonom n a.1) a.2 + rawToMvPoly n as :=
          rawToMvPoly_cons n
        rcases lt_or_eq_of_le ht with hlt | heq
        · simp only [List.filter_cons, beq_false_of_ne (ne_of_lt hlt), Bool.false_eq_true,
            ↓reduceIte, hlt, decide_true, hce, hts]; ring
        · simp only [List.filter_cons, heq, beq_self_eq_true, ↓reduceIte, lt_self_iff_false,
            decide_false, Bool.false_eq_true, hce, hts]; ring
    have hlevel_step : ∀ deg : ℕ, deg ≤ d → ∀ st : RawPoly × RawPoly × RawCert,
        RawPoly.WF n st.1 →
        (∀ t ∈ st.1, t.1.length ≤ deg ∧ (∀ u ∈ t.1, u ∈ repVars) ∧
          (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n t.1) ≤
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) →
        RawPoly.WF n st.2.1 → (∀ t ∈ st.2.1, IrredG t.1) →
        (f = 0 → st.1 = [] ∧ st.2.1 = [] ∧ st.2.2 = []) →
        RawCertValid G f st.2.2 →
        f = rawToMvPoly n st.1 + rawToMvPoly n st.2.1 + rawCertEval n st.2.2 →
        let st' := reduceOneLevel D d cpcBlks quadG st deg
        RawPoly.WF n st'.1 ∧
        (∀ t ∈ st'.1, t.1.length < deg ∧ (∀ u ∈ t.1, u ∈ repVars) ∧
          (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n t.1) ≤
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) ∧
        RawPoly.WF n st'.2.1 ∧ (∀ t ∈ st'.2.1, IrredG t.1) ∧
        (f = 0 → st'.1 = [] ∧ st'.2.1 = [] ∧ st'.2.2 = []) ∧
        RawCertValid G f st'.2.2 ∧
        f = rawToMvPoly n st'.1 + rawToMvPoly n st'.2.1 + rawCertEval n st'.2.2 := by
      intro deg hdeg st hcw hcb hrw hri_irr hf0s hcv hfe
      set high := st.1.filter fun t ↦ t.1.length == deg
      set low := st.1.filter fun t ↦ decide (t.1.length < deg)
      set cpcM := high.map (reduceTermAllCPC D d cpcBlks)
      let Pmid : RawMonom → Prop := fun m0 ↦
        m0.length ≤ deg ∧ (∀ u ∈ m0, u ∈ repVars) ∧
        (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n m0) ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)) ∧
        (m0.length = deg → ∀ xi ∈ cpcRawClasses n m net,
          ∀ gl ∈ cpcFGLMLookup D ((cpcColumnSplit n m net xi).2.length,
              cpcIdxPts n m net xi (cpcColumnSplit n m net xi).2),
            ¬ rawToMonom n (embedRawMonom (cpcColumnSplit n m net xi).2 (gl.headD ([], 0)).1) ≤
              rawToMonom n m0)
      have hcpc1 := fun t (htm : t ∈ st.1) (hte : t.1.length = deg) ↦
        reduceTermAllCPC_spec hΓ d C f hno_emp hn0 hm0 hne_b t (hcw.1 t htm).1 (hcw.1 t htm).2
          (hte.trans_le hdeg) (hcb t htm).2.1 (hcb t htm).2.2
      obtain ⟨hmidw, hmidP, hmidm⟩ := foldl_rawPolyAdd_spec low (cpcM.map Prod.fst) Pmid
        ⟨fun t ht ↦ hcw.1 t (List.mem_filter.1 ht).1, hcw.2.filter _⟩
        (fun t ht ↦ by
          obtain ⟨htm, htl⟩ := List.mem_filter.1 ht
          have hlt := of_decide_eq_true htl
          exact ⟨hlt.le, (hcb t htm).2.1, (hcb t htm).2.2, fun he ↦ absurd he (ne_of_lt hlt)⟩)
        fun p0 hp0 ↦ by
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp0
          obtain ⟨t, htf, rfl⟩ := List.mem_map.1 hpr
          obtain ⟨htm, htl⟩ := List.mem_filter.1 htf
          have hte := beq_iff_eq.1 htl
          obtain ⟨hw, hb, _, _⟩ := hcpc1 t htm hte
          exact ⟨hw, fun s hs ↦ ⟨(hb s hs).1.trans_eq hte, (hb s hs).2.1, (hb s hs).2.2.1,
            fun _ ↦ (hb s hs).2.2.2⟩⟩
      set mid := (cpcM.map Prod.fst).foldl rawPolyAdd low
      set cert1 := st.2.2 ++ (cpcM.map Prod.snd).flatten
      have hcv1 : RawCertValid G f cert1 := fun e he ↦ by
        rcases List.mem_append.1 he with h1 | h2
        · exact hcv e h1
        · obtain ⟨c, hcm, het⟩ := List.mem_flatten.1 h2
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hcm
          obtain ⟨t, htf, rfl⟩ := List.mem_map.1 hpr
          obtain ⟨htm, htl⟩ := List.mem_filter.1 htf
          exact (hcpc1 t htm (beq_iff_eq.1 htl)).2.2.1 e het
      have hfe1 : f = rawToMvPoly n mid + rawToMvPoly n st.2.1 + rawCertEval n cert1 := by
        have hhigh_eq : rawToMvPoly n high =
            ((cpcM.map Prod.fst).map (rawToMvPoly n)).sum +
            ((cpcM.map Prod.snd).map (rawCertEval n)).sum := by
          dsimp only [cpcM]
          rw [rawToMvPoly_eq_sum_map n high, List.map_map, List.map_map, List.map_map,
            List.map_map, list_sum_map_add]
          dsimp only [Function.comp_def]
          refine congrArg List.sum (List.map_congr_left fun t htf ↦ ?_)
          obtain ⟨htm, htl⟩ := List.mem_filter.1 htf
          exact (hcpc1 t htm (beq_iff_eq.1 htl)).2.2.2
        have hsp1 := hsplit_deg st.1 deg fun t ht ↦ (hcb t ht).1
        have hc1m : rawCertEval n cert1 = rawCertEval n st.2.2 +
            ((cpcM.map Prod.snd).map (rawCertEval n)).sum := by
          rw [← rawCertEval_flatten]; dsimp only [cert1]
          rw [rawCertEval_eq_sum_map, rawCertEval_eq_sum_map, rawCertEval_eq_sum_map,
            List.map_append, List.sum_append]
        linear_combination hfe + hsp1 + hhigh_eq - hmidm - hc1m
      set high2 := mid.filter fun t ↦ t.1.length == deg
      set low2 := mid.filter fun t ↦ decide (t.1.length < deg)
      let qFn : RawTerm → RawPoly × RawPoly × RawCert := fun t ↦
        match quadG.find? (fun g ↦ (rawMonomDiv t.1 (g.headD ([], 0)).1).isSome) with
        | none => ([], [t], [])
        | some g =>
            let ν := (rawMonomDiv t.1 (g.headD ([], 0)).1).getD []
            let cof := rawPolyMonom ν t.2
            (rawPolyMonomMul (-t.2) ν g.tail, [], if cof.isEmpty then [] else [(cof, g)])
      have hqFn_spec : ∀ t ∈ high2,
          RawPoly.WF n (qFn t).1 ∧
          (∀ s ∈ (qFn t).1, s.1.length < deg ∧ (∀ u ∈ s.1, u ∈ repVars) ∧
            (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n s.1) ≤
              _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) ∧
          RawPoly.WF n (qFn t).2.1 ∧ (∀ s ∈ (qFn t).2.1, IrredG s.1) ∧
          RawCertValid G f (qFn t).2.2 ∧
          monomial (rawToMonom n t.1) t.2 = rawToMvPoly n (qFn t).1 +
            rawToMvPoly n (qFn t).2.1 + rawCertEval n (qFn t).2.2 := by
        intro t htf
        obtain ⟨htm, htl⟩ := List.mem_filter.1 htf
        have hte := beq_iff_eq.1 htl
        obtain ⟨htw, htnz⟩ := hmidw.1 t htm
        obtain ⟨_, htr, hts, htcpc⟩ := hmidP t htm
        dsimp only [qFn]
        cases hf : quadG.find? (fun g ↦ (rawMonomDiv t.1 (g.headD ([], 0)).1).isSome) with
        | none =>
          exact ⟨⟨by simp, .nil⟩, by simp,
            ⟨fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨htw, htnz⟩,
              List.pairwise_singleton _ _⟩,
            fun s hs ↦ (List.mem_singleton.1 hs) ▸ hquadG.2 t.1 htw htr (htcpc hte) hf,
            rawCertValid_nil G f,
            by simp [rawToMvPoly_singleton, rawToMvPoly_nil, rawCertEval_nil]⟩
        | some g =>
          obtain ⟨hgw, hgG, q, tl, rfl, hq2, htl_s⟩ := hquadG.1 g (List.mem_of_find?_eq_some hf)
          have hfs := List.find?_some hf
          obtain ⟨ν, hνe⟩ := Option.isSome_iff_exists.1 hfs
          obtain ⟨hνw, hνm', hνl⟩ :=
            (rawMonomDiv_spec htw (hgw.1 (q, 1) List.mem_cons_self).1).1 ν hνe
          have hνm : rawToMonom n ν + rawToMonom n q = rawToMonom n t.1 :=
            (add_comm _ _).trans hνm'
          simp only [hνe, Option.getD_some, List.tail_cons]
          have htlw : RawPoly.WF n tl := ⟨fun s hs ↦ hgw.1 s (List.mem_cons_of_mem _ hs),
            (List.pairwise_cons.1 hgw.2).2⟩
          obtain ⟨hmw, hmm⟩ := rawPolyMonomMul_spec (-t.2) hνw htlw
          have hne_cof : (rawPolyMonom ν t.2).isEmpty = false := by
            simp [rawPolyMonom_of_ne ν htnz]
          obtain ⟨hcofw, hcofm⟩ := rawPolyMonom_spec hνw t.2
          obtain ⟨hgnz, hgd, _, _⟩ := rawToMvPoly_cons_leading hgw
          have hν_rep : ∀ u ∈ ν, u ∈ repVars := fun u hu ↦ by
            have hun := hνw.2 u hu
            have hc := DFunLike.congr_fun hνm ⟨u, hun⟩
            rw [Finsupp.add_apply, rawToMonom_apply, rawToMonom_apply, rawToMonom_apply] at hc
            dsimp only at hc
            have hp := List.count_pos_iff.2 hu
            exact htr u (List.count_pos_iff.1 (by omega))
          refine ⟨hmw, fun s hs ↦ ?_, ⟨by simp, .nil⟩, by simp, fun e he ↦ ?_, ?_⟩
          · rw [rawPolyMonomMul_of_ne (neg_ne_zero.2 htnz)] at hs
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
            obtain ⟨hul, hur⟩ := htl_s u hu
            obtain ⟨_, hml, hmadd⟩ := rawMonomMul_spec hνw (htlw.1 u hu).1
            dsimp only at hνl ⊢
            refine ⟨by rw [hml]; omega, fun w hw ↦ ?_, fun hfnz ↦ ?_⟩
            · rcases mem_rawMonomMul_or hνw (htlw.1 u hu).1 hw with h1 | h2
              exacts [hν_rep w h1, hur w h2]
            · have hlt := (rawMonomLt_iff_degLex_lt (htlw.1 u hu).1
                (hgw.1 (q, 1) List.mem_cons_self).1).1 ((List.pairwise_cons.1 hgw.2).1 u hu)
              rw [hmadd]
              exact (degLex_add_le_add_left (rawToMonom n ν) hlt.le).trans
                (by rw [hνm]; exact hts hfnz)
          · simp only [hne_cof, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at he
            rw [he]
            have hcof_nz : rawToMvPoly n (rawPolyMonom ν t.2) ≠ 0 := by rw [hcofm]; simp [htnz]
            refine ⟨hcofw, hgw, hgG, hcof_nz, hgnz, fun hfnz ↦ ?_⟩
            rw [_root_.MonomialOrder.degLex.degree_mul hcof_nz hgnz, hcofm,
              _root_.MonomialOrder.degLex.degree_monomial, ite_eq_right htnz, hgd, hνm]
            exact hts hfnz
          · have hce : rawToMvPoly n ((q, (1 : ℚ)) :: tl) =
                monomial (rawToMonom n q) 1 + rawToMvPoly n tl := rawToMvPoly_cons n (q, 1) tl
            have h0 : rawToMvPoly n ([] : RawPoly) = 0 := rawToMvPoly_nil n
            simp only [hne_cof, Bool.false_eq_true, ↓reduceIte]
            rw [rawCertEval_singleton, hmm, hcofm, hce, h0, add_zero,
              mul_add, monomial_mul_monomial, mul_one, hνm, map_neg, neg_mul]
            abel
      set qM := high2.map qFn
      obtain ⟨hnlw, hnlP, hnlm⟩ := foldl_rawPolyAdd_spec low2 (qM.map Prod.fst)
        (fun m0 ↦ m0.length < deg ∧ (∀ u ∈ m0, u ∈ repVars) ∧
          (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n m0) ≤
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f)))
        ⟨fun s hs ↦ hmidw.1 s (List.mem_filter.1 hs).1, hmidw.2.filter _⟩
        (fun s hs ↦ by
          obtain ⟨hsm, hsl⟩ := List.mem_filter.1 hs
          exact ⟨of_decide_eq_true hsl, (hmidP s hsm).2.1, (hmidP s hsm).2.2.1⟩)
        fun p0 hp0 ↦ by
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp0
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hpr
          exact ⟨(hqFn_spec t ht).1, (hqFn_spec t ht).2.1⟩
      obtain ⟨hnrw, hnrP, hnrm⟩ := foldl_rawPolyAdd_spec st.2.1 (qM.map fun x ↦ x.2.1)
        IrredG hrw hri_irr
        fun p0 hp0 ↦ by
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp0
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hpr
          exact ⟨(hqFn_spec t ht).2.2.1, (hqFn_spec t ht).2.2.2.1⟩
      refine ⟨hnlw, hnlP, hnrw, hnrP,
        fun hf0 ↦ by
          obtain ⟨h1, h2, h3⟩ := hf0s hf0
          have hst : st = ([], [], []) := Prod.ext h1 (Prod.ext h2 h3)
          rw [hst, reduceOneLevel_empty]; exact ⟨rfl, rfl, rfl⟩,
        fun e he ↦ ?_, ?_⟩
      · rcases List.mem_append.1 he with h1 | h2
        · exact hcv1 e h1
        · obtain ⟨c, hcm, het⟩ := List.mem_flatten.1 h2
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hcm
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hpr
          exact (hqFn_spec t ht).2.2.2.2.1 e het
      · have hsp2 := hsplit_deg mid deg fun s hs ↦ (hmidP s hs).1
        have hhigh2_eq : rawToMvPoly n high2 =
            ((qM.map Prod.fst).map (rawToMvPoly n)).sum +
            ((qM.map fun x ↦ x.2.1).map (rawToMvPoly n)).sum +
            ((qM.map fun x ↦ x.2.2).map (rawCertEval n)).sum := by
          dsimp only [qM]
          rw [rawToMvPoly_eq_sum_map n high2]
          simp only [List.map_map]
          rw [list_sum_map_add, list_sum_map_add]
          dsimp only [Function.comp_def]
          exact congrArg List.sum (List.map_congr_left fun t ht ↦ (hqFn_spec t ht).2.2.2.2.2)
        have hcm2 : rawCertEval n (cert1 ++ (qM.map fun x ↦ x.2.2).flatten) =
            rawCertEval n cert1 + ((qM.map fun x ↦ x.2.2).map (rawCertEval n)).sum := by
          rw [← rawCertEval_flatten, rawCertEval_eq_sum_map, rawCertEval_eq_sum_map,
            rawCertEval_eq_sum_map, List.map_append, List.sum_append]
        change f = rawToMvPoly n ((qM.map Prod.fst).foldl rawPolyAdd low2) +
          rawToMvPoly n ((qM.map fun x ↦ x.2.1).foldl rawPolyAdd st.2.1) +
          rawCertEval n (cert1 ++ (qM.map fun x ↦ x.2.2).flatten)
        linear_combination hfe1 + hsp2 + hhigh2_eq - hnlm - hnrm - hcm2
    have hdown : ∀ k : ℕ, k ≤ d + 1 → ∀ st : RawPoly × RawPoly × RawCert,
        RawPoly.WF n st.1 →
        (∀ t ∈ st.1, t.1.length < k ∧ (∀ u ∈ t.1, u ∈ repVars) ∧
          (f ≠ 0 → _root_.MonomialOrder.degLex.toSyn (rawToMonom n t.1) ≤
            _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree f))) →
        RawPoly.WF n st.2.1 → (∀ t ∈ st.2.1, IrredG t.1) →
        (f = 0 → st.1 = [] ∧ st.2.1 = [] ∧ st.2.2 = []) →
        RawCertValid G f st.2.2 →
        f = rawToMvPoly n st.1 + rawToMvPoly n st.2.1 + rawCertEval n st.2.2 →
        let fin := ((List.range k).reverse).foldl (reduceOneLevel D d cpcBlks quadG) st
        fin.1 = [] ∧ RawPoly.WF n fin.2.1 ∧ (∀ t ∈ fin.2.1, IrredG t.1) ∧
        (f = 0 → fin.2.2 = []) ∧ RawCertValid G f fin.2.2 ∧
        f = rawToMvPoly n fin.2.1 + rawCertEval n fin.2.2 := by
      intro k; induction k with
      | zero =>
        intro _ st _ hcb hrw hri_i hf0 hcv hfe
        have hnil : st.1 = [] := by
          cases hs : st.1 with
          | nil => rfl
          | cons t _ => have := (hcb t (hs ▸ List.mem_cons_self)).1; omega
        exact ⟨hnil, hrw, hri_i, fun h ↦ (hf0 h).2.2, hcv,
          by simpa [hnil, rawToMvPoly_nil] using hfe⟩
      | succ k ih =>
        intro hk st hcw hcb hrw hri_i hf0 hcv hfe
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.foldl_cons]
        have h1 := hlevel_step k (by omega) st hcw
          (fun t ht ↦ ⟨Nat.le_of_lt_succ (hcb t ht).1, (hcb t ht).2⟩) hrw hri_i hf0 hcv hfe
        exact ih (by omega) _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
          h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
    set s1 := rf.map (elimLinTerm d (buildLinSubTable dl n m net))
    set cur0 := (s1.map Prod.fst).foldl rawPolyAdd []
    set cert0 := (s1.map Prod.snd).flatten
    obtain ⟨_, hremw, hremi, hf0c, hcv_fin, hfe_fin⟩ := hdown (d + 1) le_rfl
      (cur0, [], cert0) hstage1.1
      (fun t ht ↦ ⟨Nat.lt_succ_of_le (hstage1.2.1 t ht).1, (hstage1.2.1 t ht).2⟩)
      ⟨by simp, .nil⟩ (by simp)
      (fun hf0 ↦ ⟨rawToMvPoly_injective hstage1.1 ⟨by simp, .nil⟩ (by
          have h : f = rawToMvPoly n cur0 + rawCertEval n cert0 := hstage1.2.2.2.2
          have hc0 : cert0 = [] := hstage1.2.2.1 hf0
          rw [hf0, hc0] at h
          simpa [rawCertEval_nil, rawToMvPoly_nil] using h.symm),
        rfl, hstage1.2.2.1 hf0⟩)
      hstage1.2.2.2.1
      (by have h : f = rawToMvPoly n cur0 + rawCertEval n cert0 := hstage1.2.2.2.2
          rw [rawToMvPoly_nil, add_zero]; exact h)
    set fin := ((List.range (d + 1)).reverse).foldl
      (reduceOneLevel D d cpcBlks quadG) (cur0, [], cert0)
    have hout : dualDiscProveMembership Γ d inp =
        if fin.2.1.isEmpty then some fin.2.2 else none :=
      have hne_nt : ¬ (netHasEmptyDom n m net = true) := by rw [hne_b]; decide
      hpm_def.trans (ite_false_eq hemp0 (ite_false_eq hn0 (ite_false_eq hm0
        (ite_false_eq hne_nt rfl))))
    rw [hout]
    by_cases hemp : fin.2.1.isEmpty = true
    · simp only [hemp, ↓reduceIte, Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, and_true]
      rintro _ rfl
      have hrem0 : rawToMvPoly n fin.2.1 = 0 := by
        rw [List.isEmpty_iff.1 hemp, rawToMvPoly_nil]
      exact hfinish fin.2.2 hf0c hcv_fin (by rw [hfe_fin, hrem0, zero_add])
    · simp only [Bool.eq_false_iff.2 hemp, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        false_implies, implies_true, true_and, forall_const]
      intro hmem
      have hrem_nz : rawToMvPoly n fin.2.1 ≠ 0 := fun h0 ↦ by
        have hc0 := rawToMvPoly_injective hremw ⟨by simp, .nil⟩
          (by simpa [rawToMvPoly_nil] using h0)
        exact hemp (List.isEmpty_iff.2 hc0)
      have hrem_in : rawToMvPoly n fin.2.1 ∈ C.combinatorialIdeal := by
        rw [show rawToMvPoly n fin.2.1 = f - rawCertEval n fin.2.2 by
          linear_combination hfe_fin.symm]
        exact C.combinatorialIdeal.sub_mem (mem_impd_iff.1 hmem) (hcert_in_ideal fin.2.2 hcv_fin)
      obtain ⟨g, hgG, hgnz, hdiv⟩ :=
        ((_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
          (fun _ _ hg0 ↦ isUnit_iff_ne_zero.2
            (_root_.MonomialOrder.leadingCoeff_ne_zero_iff.2 hg0))).1 hGB).2
          _ hrem_in hrem_nz
      cases hrc : fin.2.1 with
      | nil => simp [hrc] at hemp
      | cons hd tl =>
        rw [hrc, (rawToMvPoly_cons_leading (hrc ▸ hremw)).2.1] at hdiv
        exact hremi hd (hrc ▸ List.mem_cons_self) g hgG hgnz hdiv

/-- **Corollary 1.4** (`thm:corollary_dualdisc`, `main.tex:124–126`):
If `Γ : Language D` is a constraint language over a finite domain `D : Finset ℚ` closed under the
dual discriminator polymorphism, then for every constant degree bound `d : ℕ`:
1. Ideal membership proofs (both Gröbner membership proofs and degree-`d` membership proofs with
   respect to Algorithm 3's `degLex` Gröbner basis `dualDiscGB Γ C`) for `IMP_d(Γ)` are computable
   in polynomial time (`ComputableInPolyTime`).
2. The decision problem `IMPd Γ d` lies in `Cslib.Complexity.P`. -/
theorem thm_corollary_dualdisc {D : Finset ℚ} (Γ : Language D)
    (hΓ : Γ.IsDualDiscriminatorClosed) (d : ℕ) :
    (∃ prove : (inp : IMPdInput Γ d) →
        Option (List (MvPolynomial (Fin inp.inst.numVars) ℚ ×
                      MvPolynomial (Fin inp.inst.numVars) ℚ)),
      ComputableInPolyTime
        (fun inp ↦ (⟨inp.inst.numVars, prove inp⟩ :
          Σ n, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))))
        (encIMPdInput Γ d) encCertOut ∧
      (∀ inp : IMPdInput Γ d,
        (inp ∈ IMPd Γ d → ∃ cert, prove inp = some cert ∧
          IsGroebnerMembershipProof inp.inst (dualDiscGB Γ inp.inst : Set _) inp.poly cert ∧
          IsMembershipProof inp.inst inp.poly cert) ∧
        (inp ∉ IMPd Γ d → prove inp = none))) ∧
    IMPd Γ d ∈ Cslib.Complexity.P (encIMPdInput Γ d) := by
  let prove : (inp : IMPdInput Γ d) →
      Option (List (MvPolynomial (Fin inp.inst.numVars) ℚ ×
                    MvPolynomial (Fin inp.inst.numVars) ℚ)) :=
    fun inp ↦ (dualDiscProveMembership Γ d inp).map (rawToCert inp.inst.numVars)
  have hraw := (polytime_dualDiscProveMembership Γ d).2
  have hn_poly : ComputableInPolyTime (fun inp : IMPdInput Γ d ↦ inp.inst.numVars)
      (encIMPdInput Γ d) encUnary :=
    (ComputableInPolyTime.fst encRawInstance encRawPoly).fst'.comp (polytime_impdToRaw Γ d)
  have hpoly : ComputableInPolyTime
      (fun inp ↦ (⟨inp.inst.numVars, prove inp⟩ :
        Σ n, Option (List (MvPolynomial (Fin n) ℚ × MvPolynomial (Fin n) ℚ))))
      (encIMPdInput Γ d) encCertOut := by
    refine (hn_poly.prod hraw).of_enc_eq fun inp ↦ ?_
    change encPair encUnary (encOption (encMembershipCert inp.inst.numVars))
        (inp.inst.numVars, prove inp) =
      encPair encUnary (encOption encRawCert) (inp.inst.numVars, dualDiscProveMembership Γ d inp)
    dsimp only [prove]
    cases hc : dualDiscProveMembership Γ d inp with
    | none => rfl
    | some cert =>
      have hwf := ((dualDiscProveMembership_spec hΓ d inp).1 cert hc).2.1
      simp only [Option.map_some, encPair_apply]
      congr 1
      change true :: encMembershipCert inp.inst.numVars (rawToCert inp.inst.numVars cert) =
        true :: encRawCert cert
      exact congrArg (true :: ·) (encMembershipCert_rawToCert hwf)
  have hex : ∀ inp : IMPdInput Γ d,
      (inp ∈ IMPd Γ d → ∃ cert, prove inp = some cert ∧
        IsGroebnerMembershipProof inp.inst (dualDiscGB Γ inp.inst : Set _) inp.poly cert ∧
        IsMembershipProof inp.inst inp.poly cert) ∧
      (inp ∉ IMPd Γ d → prove inp = none) := fun inp ↦ by
    obtain ⟨hsound, hcomp⟩ := dualDiscProveMembership_spec hΓ d inp
    refine ⟨fun hmem ↦ ?_, fun hnmem ↦ ?_⟩
    · cases hc : dualDiscProveMembership Γ d inp with
      | none => exact absurd hmem (hcomp hc)
      | some rc =>
        exact ⟨rawToCert inp.inst.numVars rc, by simp [prove, hc], (hsound rc hc).2.2⟩
    · cases hc : dualDiscProveMembership Γ d inp with
      | none => simp [prove, hc]
      | some rc => exact absurd (hsound rc hc).1 hnmem
  refine ⟨⟨prove, hpoly, hex⟩, impd_mem_P_of_cert_finder hpoly fun inp ↦ ?_⟩
  refine ⟨fun hm ↦ ?_, (hex inp).2⟩
  obtain ⟨cert, heq, _, hmp⟩ := (hex inp).1 hm
  exact ⟨cert, heq, hmp⟩

end CorollaryAndSpec

/-! ### Unconditional non-degenerate ternary non-vacuity witness -/

section NonVacuity

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorems 1.3 & 4.6 and
Corollary 1.4** on the 3-element domain `ternaryDomain = {0, 1, 2}`: constructs a concrete
`∇`-closed language `Γ` containing a non-collinear 3-element permutation `{(0,0),(1,2),(2,1)}`,
a genuine two-fan `{(0,0),(0,1),(0,2),(1,1),(2,1)}`, and the ternary relation `exampleRel1` of
Example 2.10, a satisfiable 4-variable instance `C` with `3 ≤ C.solutions.card`, a nonzero
quadratic `f_yes ∈ I_C` receiving a verified nonempty membership proof at `d = 2`, and a linear
`f_no ∉ I_C` rejected by `dualDiscProveMembership`. -/
theorem dualDiscriminator_headline_nonvacuity :
    ∃ (D : Finset ℚ) (Γ : Language D) (_ : Γ.IsDualDiscriminatorClosed)
      (C : Instance Γ) (f_yes f_no : MvPolynomial (Fin C.numVars) ℚ),
      D.card = 3 ∧ C.numVars = 4 ∧ 3 ≤ C.solutions.card ∧
      _root_.MonomialOrder.degLex.IsGroebnerBasis (dualDiscGB Γ C : Set _) C.combinatorialIdeal ∧
      (∀ g ∈ dualDiscGB Γ C, g.totalDegree ≤ D.card.factorial) ∧
      f_yes ≠ 0 ∧ f_yes.totalDegree = 2 ∧
      (∃ (hyes : f_yes.totalDegree ≤ 2) (cert : RawCert),
        dualDiscProveMembership Γ 2 ⟨C, f_yes, hyes⟩ = some cert ∧ cert ≠ [] ∧
        IsGroebnerMembershipProof C (dualDiscGB Γ C : Set _) f_yes (rawToCert C.numVars cert) ∧
        IsMembershipProof C f_yes (rawToCert C.numVars cert)) ∧
      (∃ hno : f_no.totalDegree ≤ 2,
        dualDiscProveMembership Γ 2 ⟨C, f_no, hno⟩ = none ∧ ⟨C, f_no, hno⟩ ∉ IMPd Γ 2) := by
  classical
  let d0 : ternaryDomain := td0
  let d1 : ternaryDomain := td1
  let d2 : ternaryDomain := td2
  let Rperm : Relation ternaryDomain :=
    { arity := 2
      tuples := {![d0, d0], ![d1, d2], ![d2, d1]} }
  let Rfan : Relation ternaryDomain :=
    { arity := 2
      tuples := {![d0, d0], ![d0, d1], ![d0, d2], ![d1, d1], ![d2, d1]} }
  let Γ : Language ternaryDomain := {Rperm, Rfan, exampleRel1}
  have h01 : d0 ≠ d1 := by decide
  have h02 : d0 ≠ d2 := by decide
  have h12 : d1 ≠ d2 := by decide
  have hdom : ∀ u : ternaryDomain, u = d0 ∨ u = d1 ∨ u = d2 := ternaryDomain_cases
  have hΓ : Γ.IsDualDiscriminatorClosed := by
    rw [Language.isDualDiscriminatorClosed_iff]
    intro R hR
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl
    · have hBp : ∀ x y : ternaryDomain, ![x, y] ∈ Rperm.tuples ↔
          (x = d0 ∧ y = d0) ∨ (x = d1 ∧ y = d2) ∨ (x = d2 ∧ y = d1) := fun x y ↦ by
        rcases hdom x with rfl | rfl | rfl <;> rcases hdom y with rfl | rfl | rfl <;>
          simp [Rperm, h01, h01.symm, h02, h02.symm, h12, h12.symm]
      have hB : IsBinaryPolymorphism
          (dualDiscriminator : (Fin 3 → ternaryDomain) → ternaryDomain)
          {pr | ![pr.1, pr.2] ∈ Rperm.tuples} := by
        refine isDualDiscriminatorOp_dualDiscriminator.isBinaryPolymorphism_iff.2
          (Or.inl ⟨?_, ?_⟩)
        · intro a b₁ b₂ h1 h2
          change ![a, b₁] ∈ Rperm.tuples at h1; change ![a, b₂] ∈ Rperm.tuples at h2
          rw [hBp] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
            first | rfl | exact absurd h h01 | exact absurd h h01.symm |
              exact absurd h h02 | exact absurd h h02.symm |
              exact absurd h h12 | exact absurd h h12.symm
        · intro a₁ a₂ b h1 h2
          change ![a₁, b] ∈ Rperm.tuples at h1; change ![a₂, b] ∈ Rperm.tuples at h2
          rw [hBp] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
            first | rfl | exact absurd h h01 | exact absurd h h01.symm |
              exact absurd h h02 | exact absurd h h02.symm |
              exact absurd h h12 | exact absurd h h12.symm
      change Cslib.Logic.IsPolymorphism dualDiscriminator
        ((Rperm.tuples : Set (Fin 2 → ternaryDomain)))
      have heq_s : (Rperm.tuples : Set (Fin 2 → ternaryDomain)) =
          {t | (t 0, t 1) ∈ {pr : ternaryDomain × ternaryDomain | ![pr.1, pr.2] ∈ Rperm.tuples}} :=
        Set.ext fun t ↦ by
          change t ∈ Rperm.tuples ↔ ![t 0, t 1] ∈ Rperm.tuples
          rw [show ![t 0, t 1] = t by funext i; fin_cases i <;> rfl]
      rw [heq_s]; exact isBinaryPolymorphism_iff_isPolymorphism.1 hB
    · let Bf : Set (ternaryDomain × ternaryDomain) := {pr | ![pr.1, pr.2] ∈ Rfan.tuples}
      have hBf_eq : Bf = ({d0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {d1}) := by
        ext ⟨x, y⟩; change ![x, y] ∈ Rfan.tuples ↔ (x = d0 ∧ True) ∨ (True ∧ y = d1)
        rcases hdom x with rfl | rfl | rfl <;> rcases hdom y with rfl | rfl | rfl <;>
          simp [Rfan, h01, h01.symm, h02, h02.symm, h12, h12.symm]
      have hfst : fstProj Bf = Set.univ := Set.ext fun x ↦
        ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x, d1), hBf_eq.symm ▸ Or.inr ⟨trivial, rfl⟩, rfl⟩⟩
      have hsnd : sndProj Bf = Set.univ := Set.ext fun y ↦
        ⟨fun _ ↦ trivial, fun _ ↦ ⟨(d0, y), hBf_eq.symm ▸ Or.inl ⟨rfl, trivial⟩, rfl⟩⟩
      have hB : IsBinaryPolymorphism
          (dualDiscriminator : (Fin 3 → ternaryDomain) → ternaryDomain) Bf :=
        isDualDiscriminatorOp_dualDiscriminator.isBinaryPolymorphism_iff.2
          (Or.inr (Or.inr ⟨d0, hfst.symm ▸ trivial, d1, hsnd.symm ▸ trivial,
            by rw [hfst, hsnd, hBf_eq]⟩))
      change Cslib.Logic.IsPolymorphism dualDiscriminator
        ((Rfan.tuples : Set (Fin 2 → ternaryDomain)))
      have heq_s : (Rfan.tuples : Set (Fin 2 → ternaryDomain)) = {t | (t 0, t 1) ∈ Bf} :=
        Set.ext fun t ↦ by
          change t ∈ Rfan.tuples ↔ ![t 0, t 1] ∈ Rfan.tuples
          rw [show ![t 0, t 1] = t by funext i; fin_cases i <;> rfl]
      rw [heq_s]; exact isBinaryPolymorphism_iff_isPolymorphism.1 hB
    · exact ((Language.isDualDiscriminatorClosed_iff exampleCSPLanguage).1
        example_csp_dualDiscriminatorClosed) exampleRel1 exampleRel1_mem_exampleCSPLanguage
  let C : Instance Γ :=
    { numVars := 4
      constraints :=
        { ⟨Rperm, by simp [Γ], ![0, 1]⟩,
          ⟨Rfan, by simp [Γ], ![0, 2]⟩ } }
  let φ₁ : Fin 4 → ternaryDomain := ![d0, d0, d2, d0]
  let φ₂ : Fin 4 → ternaryDomain := ![d1, d2, d1, d1]
  let φ₃ : Fin 4 → ternaryDomain := ![d2, d1, d1, d2]
  have hsol_m : φ₁ ∈ C.solutions ∧ φ₂ ∈ C.solutions ∧ φ₃ ∈ C.solutions := by
    have hchk : ∀ φ : Fin 4 → ternaryDomain,
        ![φ 0, φ 1] ∈ Rperm.tuples → ![φ 0, φ 2] ∈ Rfan.tuples → φ ∈ C.solutions := by
      intro φ h1 h2; rw [Instance.mem_solutions_iff]; intro c hc
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · change (fun i : Fin 2 ↦ φ (![(0 : Fin 4), 1] i)) ∈ Rperm.tuples
        rwa [show (fun i : Fin 2 ↦ φ (![(0 : Fin 4), 1] i)) = ![φ 0, φ 1] by
          funext i; fin_cases i <;> rfl]
      · change (fun i : Fin 2 ↦ φ (![(0 : Fin 4), 2] i)) ∈ Rfan.tuples
        rwa [show (fun i : Fin 2 ↦ φ (![(0 : Fin 4), 2] i)) = ![φ 0, φ 2] by
          funext i; fin_cases i <;> rfl]
    exact ⟨hchk φ₁ (by simp [φ₁, Rperm]) (by simp [φ₁, Rfan]),
      hchk φ₂ (by simp [φ₂, Rperm]) (by simp [φ₂, Rfan]),
      hchk φ₃ (by simp [φ₃, Rperm]) (by simp [φ₃, Rfan])⟩
  have hcard3 : 3 ≤ C.solutions.card := by
    have hsub : ({φ₁, φ₂, φ₃} : Finset (Fin 4 → ternaryDomain)) ⊆ C.solutions := fun φ hφ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hφ
      rcases hφ with rfl | rfl | rfl; exacts [hsol_m.1, hsol_m.2.1, hsol_m.2.2]
    have hn12 : φ₁ ≠ φ₂ := fun h ↦ h01 (congrFun h 0)
    have hn13 : φ₁ ≠ φ₃ := fun h ↦ h02 (congrFun h 0)
    have hn23 : φ₂ ≠ φ₃ := fun h ↦ h12 (congrFun h 0)
    calc 3 = ({φ₁, φ₂, φ₃} : Finset _).card := by
          rw [Finset.card_insert_of_notMem (by simp [hn12, hn13]),
            Finset.card_insert_of_notMem (by simp [hn23]), Finset.card_singleton]
      _ ≤ C.solutions.card := Finset.card_le_card hsub
  let f_yes : MvPolynomial (Fin 4) ℚ := X 0 * (X 2 - MvPolynomial.C 1)
  have hf_yes_td : f_yes.totalDegree = 2 := by
    apply le_antisymm
    · refine (totalDegree_mul _ _).trans ?_
      have h2 : (X (2 : Fin 4) - MvPolynomial.C (1 : ℚ)).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (by simp [totalDegree_X])
      rw [totalDegree_X]; omega
    · have hm : Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 ∈ f_yes.support := by
        rw [mem_support_iff]
        have heq : f_yes = monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 - X 0 := by
          simp [f_yes, mul_sub, X, monomial_mul_monomial]
        rw [heq, coeff_sub, coeff_monomial, ite_eq_left rfl, coeff_X, ite_eq_right]
        · norm_num
        · intro he; have hc := DFunLike.congr_fun he 2; simp at hc
      have hsum2 : (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1).sum (fun _ e ↦ e) = 2 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      exact hsum2 ▸ le_totalDegree hm
  have hf_yes_nz : f_yes ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hf_yes_td; omega
  have hf_yes_mem : f_yes ∈ C.combinatorialIdeal := by
    rw [Instance.mem_combinatorialIdeal_iff]; intro φ hφ
    have hc := (Instance.mem_solutions_iff.1 hφ) ⟨Rfan, by simp [Γ], ![0, 2]⟩ (by simp [C])
    change (fun i : Fin 2 ↦ φ (![(0 : Fin 4), 2] i)) ∈ Rfan.tuples at hc
    rw [show (fun i : Fin 2 ↦ φ (![(0 : Fin 4), 2] i)) = ![φ 0, φ 2] by
      funext i; fin_cases i <;> rfl] at hc
    have h0_or_1 : (φ 0 : ℚ) = 0 ∨ (φ 2 : ℚ) = 1 := by
      simp only [Rfan, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h | h | h | h
      · exact Or.inl (congrArg Subtype.val (congrFun h 0))
      · exact Or.inl (congrArg Subtype.val (congrFun h 0))
      · exact Or.inl (congrArg Subtype.val (congrFun h 0))
      · exact Or.inr (congrArg Subtype.val (congrFun h 1))
      · exact Or.inr (congrArg Subtype.val (congrFun h 1))
    simp only [f_yes, map_mul, map_sub, eval_X, eval_C]
    rcases h0_or_1 with h | h <;> simp [h]
  let f_no : MvPolynomial (Fin 4) ℚ := X 0 - X 1
  have hf_no_td : f_no.totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have hf_no_nmem : f_no ∉ C.combinatorialIdeal := fun hm ↦ by
    have h0 := Instance.mem_combinatorialIdeal_iff.1 hm φ₂ hsol_m.2.1
    simp only [f_no, map_sub, eval_X, φ₂, Matrix.cons_val_zero, Matrix.cons_val_one, d1, d2] at h0
    exact h12 (Subtype.ext (sub_eq_zero.1 h0))
  let inp_yes : IMPdInput Γ 2 := ⟨C, f_yes, hf_yes_td.le⟩
  let inp_no : IMPdInput Γ 2 := ⟨C, f_no, hf_no_td⟩
  have hyes_ex : ∃ cert, dualDiscProveMembership Γ 2 inp_yes = some cert ∧
      IsGroebnerMembershipProof C (dualDiscGB Γ C : Set _) f_yes (rawToCert C.numVars cert) ∧
      IsMembershipProof C f_yes (rawToCert C.numVars cert) := by
    cases hc : dualDiscProveMembership Γ 2 inp_yes with
    | none =>
      exact absurd (mem_impd_iff.2 hf_yes_mem) ((dualDiscProveMembership_spec hΓ 2 inp_yes).2 hc)
    | some cert => exact ⟨cert, rfl, ((dualDiscProveMembership_spec hΓ 2 inp_yes).1 cert hc).2.2⟩
  obtain ⟨cert, hcert_eq, hgbp, hmp⟩ := hyes_ex
  have hcert_ne : cert ≠ [] := fun h0 ↦ hf_yes_nz (by simpa [h0, rawToCert_nil] using hmp.1)
  have hno_eq : dualDiscProveMembership Γ 2 inp_no = none := by
    cases hc : dualDiscProveMembership Γ 2 inp_no with
    | none => rfl
    | some c =>
      exact absurd (mem_impd_iff.1 ((dualDiscProveMembership_spec hΓ 2 inp_no).1 c hc).1)
        hf_no_nmem
  obtain ⟨hGB, hdeg⟩ := dualDiscGB_isGroebnerBasis hΓ C
  have hD3 : ternaryDomain.card = 3 := by decide
  exact ⟨ternaryDomain, Γ, hΓ, C, f_yes, f_no, hD3, rfl, hcard3, hGB,
    fun g hg ↦ (hdeg g hg).2.2, hf_yes_nz, hf_yes_td,
    ⟨hf_yes_td.le, cert, hcert_eq, hcert_ne, hgbp, hmp⟩,
    ⟨hf_no_td, hno_eq, fun h ↦ hf_no_nmem (mem_impd_iff.1 h)⟩⟩

end NonVacuity

end Papers.arxiv_2410_22102
