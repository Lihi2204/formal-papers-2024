module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.CohenDeltaExtraction

/-!
# Ground-Model Nice-Name Bundles and First-Order Forcing Bridges

This module constructs the ground-model nice-name bundles `Γ_ζ` for sequences `γ_ζ : ℕ → ω₂^M`
directly inside `M` from `vDotAll`, and proves the syntactic forcing equivalence between the
first-order triple-membership formula `tripleInSet ň ľ π Γ_ζ` and `ForcesMem` into
`vDotAll(⟨⟨n, γ_ζ(n)⟩, l⟩)` for Proposition `\label{non-compact}` of Damian Głodkowski and Piotr
Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), under standard Lean axioms.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

section SyntacticBridges

universe u

private lemma isUpairBForm_eq {α : Type*} {n : ℕ}
    (x y u : Language.set.Term (α ⊕ Fin n)) :
    isUpairBForm x y u =
      let lift := Term.relabel (Sum.map id (Fin.castSucc (n := n)))
      let z := Term.var (Sum.inr (Fin.last n))
      ((z.bdMem (lift u)).iff ((z.bdEqual (lift x)) ⊔ (z.bdEqual (lift y)))).all := rfl

private lemma isPairBForm_eq {α : Type*} {n : ℕ}
    (x y z : Language.set.Term (α ⊕ Fin n)) :
    isPairBForm x y z =
      let lift := Term.relabel (Sum.map id (Fin.castSucc (n := n)))
      let u := Term.var (Sum.inr (Fin.last n))
      ((u.bdMem (lift z)).iff
        ((isUpairBForm (lift x) (lift x) u) ⊔ (isUpairBForm (lift x) (lift y) u))).all := rfl

private lemma pfaUpairN_eq (one a b : ZFSet.{u}) :
    ZFSet.pfaUpairN one a b = {ZFSet.pair a one, ZFSet.pair b one} := rfl

private lemma singletonName_eq (one a : ZFSet.{u}) :
    ZFSet.singletonName one a = {ZFSet.pair a one} := rfl

private lemma pfaPairN_eq (one a b : ZFSet.{u}) :
    ZFSet.pfaPairN one a b =
      ZFSet.pfaUpairN one (ZFSet.singletonName one a) (ZFSet.pfaUpairN one a b) := rfl

/-- `PfaForces` equivalence for `pair` on check names:
`r ⊩* isPairBForm ǎ b̌ z ↔ r ⊩* z = ⟨a, b⟩̌`. -/
theorem forces_isPairBForm_checkName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one r a b : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) (hr : r ∈ pSet)
    {α : Type*} {n : ℕ} (x y w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hx : evalSetTerm x v xs = ZFSet.checkName one a)
    (hy : evalSetTerm y v xs = ZFSet.checkName one b)
    (hwM : evalSetTerm w v xs ∈ M) :
    PfaForces M pSet leSet r (isPairBForm x y w) v xs ↔
      ForcesEq pSet leSet r (evalSetTerm w v xs) (ZFSet.checkName one (ZFSet.pair a b)) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have habM : ZFSet.pair a b ∈ M := hrud.pair_mem haM hbM
  have hchkM : ZFSet.checkName one (ZFSet.pair a b) ∈ M := hM.checkName_mem hone habM
  constructor
  · intro hpair
    rw [forcesEq_iff_forall_forcesMem htr hP hwM hchkM hr]
    intro π hπM q hq hqr
    rw [isPairBForm_eq, pfa_all] at hpair
    have hτ := hpair.2 π hπM
    simp only [BoundedFormula.iff, pfa_inf_iff hP, pfa_imp, pfa_bdMem,
      evalSetTerm_var_inr, Fin.snoc_last] at hτ
    have hlift_w : evalSetTerm (w.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs π) =
        evalSetTerm w v xs := by
      cases w with
      | var z => cases z <;> simp
      | func f _ => exact Empty.elim f
    have hlift_x : evalSetTerm (x.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs π) =
        ZFSet.checkName one a := by
      rw [← hx]
      cases x with
      | var z => cases z <;> simp
      | func f _ => exact Empty.elim f
    have hlift_y : evalSetTerm (y.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs π) =
        ZFSet.checkName one b := by
      rw [← hy]
      cases y with
      | var z => cases z <;> simp
      | func f _ => exact Empty.elim f
    rw [hlift_w] at hτ
    have haa : ({a, a} : ZFSet.{u}) = {a} := by ext u; simp
    have hup : PfaForces M pSet leSet q
        ((isUpairBForm (x.relabel (Sum.map id Fin.castSucc))
            (x.relabel (Sum.map id Fin.castSucc)) (Term.var (Sum.inr (Fin.last n)))) ⊔
          (isUpairBForm (x.relabel (Sum.map id Fin.castSucc))
            (y.relabel (Sum.map id Fin.castSucc)) (Term.var (Sum.inr (Fin.last n)))))
        v (Fin.snoc xs π) ↔
        ForcesMem pSet leSet q π (ZFSet.checkName one (ZFSet.pair a b)) := by
      rw [pfa_sup_iff hP]
      constructor
      · rintro ⟨_, hd⟩
        refine forcesMem_of_dense hP hq fun r' hr' hr'q ↦ ?_
        obtain ⟨s, hs, hsr', h1 | h2⟩ := hd r' hr' hr'q
        · rw [forces_isUpairBForm_checkName_iff hM hP hone haM haM hs _ _ _ _ _
            hlift_x hlift_x (by simpa using hπM)] at h1
          simp only [evalSetTerm_var_inr, Fin.snoc_last] at h1
          have hmemaa : ({a, a} : ZFSet.{u}) ∈ ZFSet.pair a b := by
            rw [ZFSet.pair, haa]
            exact ZFSet.mem_insert_iff.mpr (Or.inl rfl)
          exact ⟨s, hs, hsr', ForcesMem.congr_left hP h1.symm
            ((forcesMem_checkName_iff hP hs).mpr hmemaa)⟩
        · rw [forces_isUpairBForm_checkName_iff hM hP hone haM hbM hs _ _ _ _ _
            hlift_x hlift_y (by simpa using hπM)] at h2
          simp only [evalSetTerm_var_inr, Fin.snoc_last] at h2
          have hmemab : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by
            rw [ZFSet.pair]
            exact ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
          exact ⟨s, hs, hsr', ForcesMem.congr_left hP h2.symm
            ((forcesMem_checkName_iff hP hs).mpr hmemab)⟩
      · intro hmem
        refine ⟨hq, fun r' hr' hr'q ↦ ?_⟩
        obtain ⟨s, hs, hsr', z, hz, hEq⟩ := forcesMem_checkName_left hmem r' hr' hr'q
        rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
        rcases hz with rfl | rfl
        · refine ⟨s, hs, hsr', .inl ?_⟩
          rw [forces_isUpairBForm_checkName_iff hM hP hone haM haM hs _ _ _ _ _
            hlift_x hlift_x (by simpa using hπM)]
          simpa [haa] using hEq
        · refine ⟨s, hs, hsr', .inr ?_⟩
          rw [forces_isUpairBForm_checkName_iff hM hP hone haM hbM hs _ _ _ _ _
            hlift_x hlift_y (by simpa using hπM)]
          simpa using hEq
    exact ⟨fun hmem ↦ hup.mp (hτ.1.2 q hq hqr hmem), fun hmem ↦ hτ.2.2 q hq hqr (hup.mpr hmem)⟩
  · intro hEq
    let t0 : Language.set.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 0)
    let t1 : Language.set.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 1)
    let t2 : Language.set.Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 2)
    have h0 := forces_isPairBForm_checkName hM hP hone haM hbM hr t0 t1 t2 Empty.elim
      ![ZFSet.checkName one a, ZFSet.checkName one b, ZFSet.checkName one (ZFSet.pair a b)]
      rfl rfl rfl
    have h1 := PfaForces.congr_eq (v' := Empty.elim)
      (xs' := ![ZFSet.checkName one a, ZFSet.checkName one b, evalSetTerm w v xs])
      hP (fun e ↦ e.elim) (fun i ↦ by
      fin_cases i
      · exact forcesEq_refl hP hr
      · exact forcesEq_refl hP hr
      · exact hEq.symm) h0
    rw [isPairBForm_eq, pfa_all] at h1 ⊢
    refine ⟨hr, fun τ hτ ↦ ?_⟩
    have hc := h1.2 τ hτ
    have hlift_w : evalSetTerm (w.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs τ) =
        evalSetTerm w v xs := by
      cases w with | var z => cases z <;> simp | func f _ => exact Empty.elim f
    have hlift_x2' : ∀ τ',
        evalSetTerm (Term.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) x) v
          (Fin.snoc (Fin.snoc xs τ) τ') = ZFSet.checkName one a := by
      intro τ'; rw [← hx]; cases x with | var z => cases z <;> simp | func f _ => exact Empty.elim f
    have hlift_y2' : ∀ τ',
        evalSetTerm (Term.relabel (Sum.map id (Fin.castSucc ∘ Fin.castSucc)) y) v
          (Fin.snoc (Fin.snoc xs τ) τ') = ZFSet.checkName one b := by
      intro τ'; rw [← hy]; cases y with | var z => cases z <;> simp | func f _ => exact Empty.elim f
    simp only [BoundedFormula.iff, pfa_inf_iff hP, pfa_imp, pfa_bdMem,
      pfa_sup_iff hP, isUpairBForm_eq, pfa_all, Term.bdEqual, pfa_equal] at hc ⊢
    simpa [hlift_w, hlift_x2', hlift_y2', t0, t1, t2] using hc

/-- Bounded formula asserting `⟨x, y⟩ ∈ R`. -/
def pairInSetBForm {α : Type*} {k : ℕ} (x y R : Language.set.Term (α ⊕ Fin k)) :
    Language.set.BoundedFormula α k :=
  let lift := Term.relabel (Sum.map id (Fin.castSucc (n := k)))
  let z := Term.var (Sum.inr (Fin.last k))
  ((isPairBForm (lift x) (lift y) z) ⊓ (z.bdMem (lift R))).ex

/-- Bounded formula asserting `⟨⟨n, l⟩, j⟩ ∈ Γ`. -/
def tripleInSetBForm {α : Type*} {k : ℕ}
    (tn tl tj tΓ : Language.set.Term (α ⊕ Fin k)) :
    Language.set.BoundedFormula α k :=
  let lift := Term.relabel (Sum.map id (Fin.castSucc (n := k)))
  let nl := Term.var (Sum.inr (Fin.last k))
  ((isPairBForm (lift tn) (lift tl) nl) ⊓ (pairInSetBForm nl (lift tj) (lift tΓ))).ex

/-- Realization of `pairInSetBForm` in any transitive `ZF`-model `M`. -/
theorem realize_pairInSetBForm {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Type*} {k : ℕ} (x y R : Language.set.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    (pairInSetBForm x y R).Realize v xs ↔
      ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1 ∈
        (R.realize (Sum.elim v xs)).1 := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  simp only [pairInSetBForm, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairBForm hM, Term.realize_bdMem]
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin k)) (a : M),
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs a)) =
        t.realize (Sum.elim v xs) := by
    intro t a
    cases t with
    | var z => cases z <;> simp
    | func f _ => exact Empty.elim f
  constructor
  · rintro ⟨a, ha, hmem⟩
    simp only [hlift, Term.realize_var, Sum.elim_inr, Fin.snoc_last] at ha hmem
    exact ha ▸ hmem
  · intro hmem
    refine ⟨⟨ZFSet.pair (x.realize (Sum.elim v xs)).1 (y.realize (Sum.elim v xs)).1,
      hrud.pair_mem (x.realize (Sum.elim v xs)).2 (y.realize (Sum.elim v xs)).2⟩, ?_⟩
    simp [hlift, hmem]

/-- Realization of `tripleInSetBForm` in any transitive `ZF`-model `M`. -/
theorem realize_tripleInSetBForm {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Type*} {k : ℕ} (tn tl tj tΓ : Language.set.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    (tripleInSetBForm tn tl tj tΓ).Realize v xs ↔
      ZFSet.pair (ZFSet.pair (tn.realize (Sum.elim v xs)).1 (tl.realize (Sum.elim v xs)).1)
        (tj.realize (Sum.elim v xs)).1 ∈ (tΓ.realize (Sum.elim v xs)).1 := by
  let hrud := hM.isRudimentaryClosed
  simp only [tripleInSetBForm, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairBForm hM, realize_pairInSetBForm hM]
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin k)) (a : M),
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs a)) =
        t.realize (Sum.elim v xs) := by
    intro t a
    cases t with
    | var z => cases z <;> simp
    | func f _ => exact Empty.elim f
  constructor
  · rintro ⟨a, ha, hmem⟩
    simp only [hlift, Term.realize_var, Sum.elim_inr, Fin.snoc_last] at ha hmem
    exact ha ▸ hmem
  · intro hmem
    refine ⟨⟨ZFSet.pair (tn.realize (Sum.elim v xs)).1 (tl.realize (Sum.elim v xs)).1,
      hrud.pair_mem (tn.realize (Sum.elim v xs)).2 (tl.realize (Sum.elim v xs)).2⟩, ?_⟩
    simp [hlift, hmem]

/-- Syntactic characterization of forcing `pairInSetBForm ǎ b̌ R` on check names `(ǎ, b̌)`. -/
theorem forces_pairInSetBForm_checkName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one p a b : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) (hp : p ∈ pSet)
    {α : Type*} {k : ℕ} (x y R : Language.set.Term (α ⊕ Fin k))
    (v : α → ZFSet.{u}) (xs : Fin k → ZFSet.{u})
    (hx : evalSetTerm x v xs = ZFSet.checkName one a)
    (hy : evalSetTerm y v xs = ZFSet.checkName one b) :
    PfaForces M pSet leSet p (pairInSetBForm x y R) v xs ↔
      ForcesMem pSet leSet p (ZFSet.checkName one (ZFSet.pair a b)) (evalSetTerm R v xs) := by
  let hrud := hM.isRudimentaryClosed
  have habM : ZFSet.pair a b ∈ M := hrud.pair_mem haM hbM
  have hchkM : ZFSet.checkName one (ZFSet.pair a b) ∈ M := hM.checkName_mem hone habM
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin k)) (τ : ZFSet.{u}),
      evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs τ) = evalSetTerm t v xs := by
    intro t τ
    cases t with
    | var z => cases z <;> simp
    | func f _ => exact Empty.elim f
  rw [pairInSetBForm, pfa_ex_iff]
  constructor
  · rintro ⟨_, hd⟩
    refine forcesMem_of_dense hP hp fun q hq hqp ↦ ?_
    obtain ⟨r, hr, hrq, τ, hτM, hinf⟩ := hd q hq hqp
    rw [pfa_inf_iff hP, pfa_bdMem, hlift, evalSetTerm_var_inr, Fin.snoc_last] at hinf
    have hEq := (forces_isPairBForm_checkName_iff hM hP hone haM hbM hr _ _ _ _ _
      ((hlift x τ).trans hx) ((hlift y τ).trans hy) (by simpa using hτM)).mp hinf.1
    simp only [evalSetTerm_var_inr, Fin.snoc_last] at hEq
    exact ⟨r, hr, hrq, ForcesMem.congr_left hP hEq hinf.2⟩
  · intro hmem
    refine ⟨hp, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName one (ZFSet.pair a b),
      hchkM, ?_⟩⟩
    rw [pfa_inf_iff hP, pfa_bdMem, hlift, evalSetTerm_var_inr, Fin.snoc_last]
    refine ⟨?_, hmem.mono hP hq hqp⟩
    exact (forces_isPairBForm_checkName_iff hM hP hone haM hbM hq _ _ _ _ _
      ((hlift x _).trans hx) ((hlift y _).trans hy) (by simpa using hchkM)).mpr
      (by simpa using forcesEq_refl hP hq)

/-- Forcing characterization of `isUpairBForm x y u` for arbitrary names `x, y, u ∈ M`. -/
theorem forces_isUpairBForm_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one p : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (hp : p ∈ pSet)
    {α : Type*} {n : ℕ} (x y u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hxM : evalSetTerm x v xs ∈ M) (hyM : evalSetTerm y v xs ∈ M)
    (huM : evalSetTerm u v xs ∈ M) :
    PfaForces M pSet leSet p (isUpairBForm x y u) v xs ↔
      ForcesEq pSet leSet p (evalSetTerm u v xs)
        (ZFSet.pfaUpairN one (evalSetTerm x v xs) (evalSetTerm y v xs)) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  set xv := evalSetTerm x v xs; set yv := evalSetTerm y v xs; set uv := evalSetTerm u v xs
  have hupM : ZFSet.pfaUpairN one xv yv ∈ M := by
    rw [pfaUpairN_eq]
    exact hrud.upair_mem (hrud.pair_mem hxM hone) (hrud.pair_mem hyM hone)
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin n)) (τ : ZFSet.{u}),
      evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs τ) = evalSetTerm t v xs := by
    intro t τ; cases t with | var z => cases z <;> simp | func f _ => exact Empty.elim f
  have hmem_up : ∀ {q τ : ZFSet.{u}}, q ∈ pSet →
      (ForcesMem pSet leSet q τ (ZFSet.pfaUpairN one xv yv) ↔
        PfaForces M pSet leSet q
          (((Term.var (Sum.inr (Fin.last n))).bdEqual (x.relabel (Sum.map id Fin.castSucc))) ⊔
            ((Term.var (Sum.inr (Fin.last n))).bdEqual (y.relabel (Sum.map id Fin.castSucc))))
          v (Fin.snoc xs τ)) := by
    intro q τ hq
    rw [pfa_sup_iff hP]
    simp only [Term.bdEqual, pfa_equal, evalSetTerm_var_inr, Fin.snoc_last, hlift]
    constructor
    · intro hmem
      refine ⟨hq, fun r hr hrq ↦ ?_⟩
      obtain ⟨s, hs, hsr, π', s', hπ'mem, hs', hrs', hEq⟩ := hmem.2 r hr hrq
      rw [pfaUpairN_eq, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hπ'mem
      rcases hπ'mem with hp1 | hp2
      · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp1
        exact ⟨s, hs, hsr, .inl hEq⟩
      · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp2
        exact ⟨s, hs, hsr, .inr hEq⟩
    · rintro ⟨_, hd⟩
      refine forcesMem_of_dense hP hq fun r hr hrq ↦ ?_
      obtain ⟨s, hs, hsr, hEq | hEq⟩ := hd r hr hrq
      · exact ⟨s, hs, hsr, ForcesMem.congr_left hP hEq.symm
          (forcesMem_of_pair_mem hP hs hP.1 (hP.2.2.2.2 s hs)
            (ZFSet.mem_insert_iff.mpr (.inl rfl)))⟩
      · exact ⟨s, hs, hsr, ForcesMem.congr_left hP hEq.symm
          (forcesMem_of_pair_mem hP hs hP.1 (hP.2.2.2.2 s hs)
            (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))))⟩
  rw [forcesEq_iff_forall_forcesMem htr hP huM hupM hp]
  simp only [isUpairBForm_eq, pfa_all, BoundedFormula.iff, pfa_inf_iff hP, pfa_imp,
    pfa_bdMem, evalSetTerm_var_inr, Fin.snoc_last, hlift]
  constructor
  · rintro ⟨_, hall⟩ τ hτ q hq hqp
    obtain ⟨h1, h2⟩ := hall τ hτ
    exact ⟨fun hmem ↦ (hmem_up hq).mpr (h1.2 q hq hqp hmem),
      fun hmem ↦ h2.2 q hq hqp ((hmem_up hq).mp hmem)⟩
  · intro hall
    refine ⟨hp, fun τ hτ ↦
      ⟨⟨hp, fun q hq hqp hmem ↦ (hmem_up hq).mp ((hall τ hτ q hq hqp).mp hmem)⟩,
       ⟨hp, fun q hq hqp hsup ↦ (hall τ hτ q hq hqp).mpr ((hmem_up hq).mpr hsup)⟩⟩⟩

/-- Forcing characterization of `isPairBForm x y w` for arbitrary names `x, y, w ∈ M`. -/
theorem forces_isPairBForm_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one p : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (hp : p ∈ pSet)
    {α : Type*} {n : ℕ} (x y w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hxM : evalSetTerm x v xs ∈ M) (hyM : evalSetTerm y v xs ∈ M)
    (hwM : evalSetTerm w v xs ∈ M) :
    PfaForces M pSet leSet p (isPairBForm x y w) v xs ↔
      ForcesEq pSet leSet p (evalSetTerm w v xs)
        (ZFSet.pfaPairN one (evalSetTerm x v xs) (evalSetTerm y v xs)) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  set xv := evalSetTerm x v xs; set yv := evalSetTerm y v xs; set wv := evalSetTerm w v xs
  have hsingM : ZFSet.singletonName one xv ∈ M :=
    hrud.singleton_mem (hrud.pair_mem hxM hone)
  have hupM : ZFSet.pfaUpairN one xv yv ∈ M :=
    hrud.upair_mem (hrud.pair_mem hxM hone) (hrud.pair_mem hyM hone)
  have hpairM : ZFSet.pfaPairN one xv yv ∈ M := by
    rw [pfaPairN_eq, pfaUpairN_eq]
    exact hrud.upair_mem (hrud.pair_mem hsingM hone) (hrud.pair_mem hupM hone)
  have hsing_eq : ZFSet.singletonName one xv = ZFSet.pfaUpairN one xv xv := by
    ext z; simp [singletonName_eq, pfaUpairN_eq]
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin n)) (τ : ZFSet.{u}),
      evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs τ) = evalSetTerm t v xs := by
    intro t τ; cases t with | var z => cases z <;> simp | func f _ => exact Empty.elim f
  have hmem_pair : ∀ {q τ : ZFSet.{u}}, q ∈ pSet → τ ∈ M →
      (ForcesMem pSet leSet q τ (ZFSet.pfaPairN one xv yv) ↔
        PfaForces M pSet leSet q
          ((isUpairBForm (x.relabel (Sum.map id Fin.castSucc))
              (x.relabel (Sum.map id Fin.castSucc)) (Term.var (Sum.inr (Fin.last n)))) ⊔
            (isUpairBForm (x.relabel (Sum.map id Fin.castSucc))
              (y.relabel (Sum.map id Fin.castSucc)) (Term.var (Sum.inr (Fin.last n)))))
          v (Fin.snoc xs τ)) := by
    intro q τ hq hτM
    rw [pfa_sup_iff hP]
    constructor
    · intro hmem
      refine ⟨hq, fun r hr hrq ↦ ?_⟩
      obtain ⟨s, hs, hsr, π', _, hπ'mem, _, _, hEq⟩ := hmem.2 r hr hrq
      rw [pfaPairN_eq, pfaUpairN_eq, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hπ'mem
      rcases hπ'mem with hp1 | hp2
      · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp1
        refine ⟨s, hs, hsr, .inl ?_⟩
        rw [forces_isUpairBForm_iff hM hP hone hs _ _ _ _ _
          (by simpa [hlift] using hxM) (by simpa [hlift] using hxM) (by simpa using hτM)]
        simpa [evalSetTerm_var_inr, Fin.snoc_last, hlift, hsing_eq] using hEq
      · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp2
        refine ⟨s, hs, hsr, .inr ?_⟩
        rw [forces_isUpairBForm_iff hM hP hone hs _ _ _ _ _
          (by simpa [hlift] using hxM) (by simpa [hlift] using hyM) (by simpa using hτM)]
        simpa [evalSetTerm_var_inr, Fin.snoc_last, hlift] using hEq
    · rintro ⟨_, hd⟩
      refine forcesMem_of_dense hP hq fun r hr hrq ↦ ?_
      obtain ⟨s, hs, hsr, h1 | h2⟩ := hd r hr hrq
      · rw [forces_isUpairBForm_iff hM hP hone hs _ _ _ _ _
          (by simpa [hlift] using hxM) (by simpa [hlift] using hxM) (by simpa using hτM)] at h1
        simp only [evalSetTerm_var_inr, Fin.snoc_last, hlift] at h1
        rw [← hsing_eq] at h1
        exact ⟨s, hs, hsr, ForcesMem.congr_left hP h1.symm
          (forcesMem_of_pair_mem hP hs hP.1 (hP.2.2.2.2 s hs)
            (ZFSet.mem_insert_iff.mpr (.inl rfl)))⟩
      · rw [forces_isUpairBForm_iff hM hP hone hs _ _ _ _ _
          (by simpa [hlift] using hxM) (by simpa [hlift] using hyM) (by simpa using hτM)] at h2
        simp only [evalSetTerm_var_inr, Fin.snoc_last, hlift] at h2
        exact ⟨s, hs, hsr, ForcesMem.congr_left hP h2.symm
          (forcesMem_of_pair_mem hP hs hP.1 (hP.2.2.2.2 s hs)
            (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))))⟩
  rw [forcesEq_iff_forall_forcesMem htr hP hwM hpairM hp]
  simp only [isPairBForm_eq, pfa_all, BoundedFormula.iff, pfa_inf_iff hP, pfa_imp,
    pfa_bdMem, evalSetTerm_var_inr, Fin.snoc_last, hlift]
  constructor
  · rintro ⟨_, hall⟩ τ hτ q hq hqp
    obtain ⟨h1, h2⟩ := hall τ hτ
    exact ⟨fun hmem ↦ (hmem_pair hq hτ).mpr (h1.2 q hq hqp hmem),
      fun hmem ↦ h2.2 q hq hqp ((hmem_pair hq hτ).mp hmem)⟩
  · intro hall
    refine ⟨hp, fun τ hτ ↦
      ⟨⟨hp, fun q hq hqp hmem ↦ (hmem_pair hq hτ).mp ((hall τ hτ q hq hqp).mp hmem)⟩,
       ⟨hp, fun q hq hqp hsup ↦ (hall τ hτ q hq hqp).mpr ((hmem_pair hq hτ).mpr hsup)⟩⟩⟩

/-- Syntactic characterization of forcing `pairInSetBForm x y R` for arbitrary `x, y ∈ M`. -/
theorem forces_pairInSetBForm_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one p : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (hp : p ∈ pSet)
    {α : Type*} {k : ℕ} (x y R : Language.set.Term (α ⊕ Fin k))
    (v : α → ZFSet.{u}) (xs : Fin k → ZFSet.{u})
    (hxM : evalSetTerm x v xs ∈ M) (hyM : evalSetTerm y v xs ∈ M) :
    PfaForces M pSet leSet p (pairInSetBForm x y R) v xs ↔
      ForcesMem pSet leSet p (ZFSet.pfaPairN one (evalSetTerm x v xs) (evalSetTerm y v xs))
        (evalSetTerm R v xs) := by
  let hrud := hM.isRudimentaryClosed
  have hsingM : ZFSet.singletonName one (evalSetTerm x v xs) ∈ M :=
    hrud.singleton_mem (hrud.pair_mem hxM hone)
  have hupM : ZFSet.pfaUpairN one (evalSetTerm x v xs) (evalSetTerm y v xs) ∈ M :=
    hrud.upair_mem (hrud.pair_mem hxM hone) (hrud.pair_mem hyM hone)
  have hpairM : ZFSet.pfaPairN one (evalSetTerm x v xs) (evalSetTerm y v xs) ∈ M := by
    rw [pfaPairN_eq, pfaUpairN_eq]
    exact hrud.upair_mem (hrud.pair_mem hsingM hone) (hrud.pair_mem hupM hone)
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin k)) (τ : ZFSet.{u}),
      evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs τ) = evalSetTerm t v xs := by
    intro t τ; cases t with | var z => cases z <;> simp | func f _ => exact Empty.elim f
  rw [pairInSetBForm, pfa_ex_iff]
  constructor
  · rintro ⟨_, hd⟩
    refine forcesMem_of_dense hP hp fun q hq hqp ↦ ?_
    obtain ⟨r, hr, hrq, τ, hτM, hinf⟩ := hd q hq hqp
    rw [pfa_inf_iff hP, pfa_bdMem, hlift, evalSetTerm_var_inr, Fin.snoc_last] at hinf
    have hEq := (forces_isPairBForm_iff hM hP hone hr _ _ _ _ _
      (by simpa [hlift] using hxM) (by simpa [hlift] using hyM) (by simpa using hτM)).mp hinf.1
    simp only [evalSetTerm_var_inr, Fin.snoc_last, hlift] at hEq
    exact ⟨r, hr, hrq, ForcesMem.congr_left hP hEq hinf.2⟩
  · intro hmem
    refine ⟨hp, fun q hq hqp ↦
      ⟨q, hq, hP.2.2.1 q hq, ZFSet.pfaPairN one (evalSetTerm x v xs) (evalSetTerm y v xs),
       hpairM, ?_⟩⟩
    rw [pfa_inf_iff hP, pfa_bdMem, hlift, evalSetTerm_var_inr, Fin.snoc_last]
    refine ⟨?_, hmem.mono hP hq hqp⟩
    exact (forces_isPairBForm_iff hM hP hone hq _ _ _ _ _
      (by simpa [hlift] using hxM) (by simpa [hlift] using hyM) (by simpa using hpairM)).mpr
      (by simpa [hlift] using forcesEq_refl hP hq)

/-- Syntactic characterization of forcing `tripleInSetBForm ň ľ π Γ` for ground `n, l ∈ M`
and arbitrary name `π ∈ M`. -/
theorem forces_tripleInSetBForm_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one p a b : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) (hp : p ∈ pSet)
    {α : Type*} {k : ℕ} (tn tl tj tΓ : Language.set.Term (α ⊕ Fin k))
    (v : α → ZFSet.{u}) (xs : Fin k → ZFSet.{u})
    (hn : evalSetTerm tn v xs = ZFSet.checkName one a)
    (hl : evalSetTerm tl v xs = ZFSet.checkName one b)
    (hπM : evalSetTerm tj v xs ∈ M) :
    PfaForces M pSet leSet p (tripleInSetBForm tn tl tj tΓ) v xs ↔
      ForcesMem pSet leSet p
        (ZFSet.pfaPairN one (ZFSet.checkName one (ZFSet.pair a b)) (evalSetTerm tj v xs))
        (evalSetTerm tΓ v xs) := by
  let hrud := hM.isRudimentaryClosed
  have habM : ZFSet.pair a b ∈ M := hrud.pair_mem haM hbM
  have hchkM : ZFSet.checkName one (ZFSet.pair a b) ∈ M := hM.checkName_mem hone habM
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin k)) (τ : ZFSet.{u}),
      evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs τ) = evalSetTerm t v xs := by
    intro t τ; cases t with | var z => cases z <;> simp | func f _ => exact Empty.elim f
  rw [tripleInSetBForm, pfa_ex_iff]
  constructor
  · rintro ⟨_, hd⟩
    refine forcesMem_of_dense hP hp fun q hq hqp ↦ ?_
    obtain ⟨r, hr, hrq, τ, hτM, hinf⟩ := hd q hq hqp
    rw [pfa_inf_iff hP] at hinf
    have hEq := (forces_isPairBForm_checkName_iff hM hP hone haM hbM hr _ _ _ _ _
      ((hlift tn τ).trans hn) ((hlift tl τ).trans hl) (by simpa using hτM)).mp hinf.1
    simp only [evalSetTerm_var_inr, Fin.snoc_last] at hEq
    have hpair := PfaForces.congr_eq (v' := v)
      (xs' := Fin.snoc xs (ZFSet.checkName one (ZFSet.pair a b)))
      hP (fun _ ↦ forcesEq_refl hP hr) (fun i ↦
      Fin.lastCases (by simpa using hEq)
        (fun j ↦ by simp only [Fin.snoc_castSucc]; exact forcesEq_refl hP hr) i) hinf.2
    rw [forces_pairInSetBForm_iff hM hP hone hr _ _ _ _ _
      (by simpa using hchkM) (by simpa [hlift] using hπM)] at hpair
    simp only [evalSetTerm_var_inr, Fin.snoc_last, hlift] at hpair
    exact ⟨r, hr, hrq, hpair⟩
  · intro hmem
    refine ⟨hp, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName one (ZFSet.pair a b),
      hchkM, ?_⟩⟩
    rw [pfa_inf_iff hP]
    refine ⟨?_, ?_⟩
    · exact (forces_isPairBForm_checkName_iff hM hP hone haM hbM hq _ _ _ _ _
        ((hlift tn _).trans hn) ((hlift tl _).trans hl) (by simpa using hchkM)).mpr
        (by simpa using forcesEq_refl hP hq)
    · rw [forces_pairInSetBForm_iff hM hP hone hq _ _ _ _ _
        (by simpa using hchkM) (by simpa [hlift] using hπM)]
      simpa [evalSetTerm_var_inr, Fin.snoc_last, hlift] using hmem.mono hP hq hqp

/-- Constructs the ground-model nice name `Γ ∈ M` for a single sequence `g : ω → ω₂^M` inside `M`
directly from `(vDotAll, g)`, matching `vDotAll(⟨⟨n, g(n)⟩, l⟩)` at every `(n, l, j)`. -/
theorem build_gamma_from_vDotAll {M : ZFClass.{u}}
    (hM : M.IsZFCModel) (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M)
    {vDotAll g : ZFSet.{u}} (hvDotAllM : vDotAll ∈ M) (hgM : g ∈ M)
    (hvDotAllFunc : ZFSet.IsFunc
      ((Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet)
      (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) vDotAll)
    (hgFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet g) :
    ∃ Γ ∈ M,
      Γ ⊆ (ZFSet.iUnion fun x : ((Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet).prod
        Ordinal.omega0.toZFSet) ↦ {ZFSet.checkName ∅ x.1}).prod (cohenPSet M) ∧
      (∀ (n l j : ℕ) (p : ZFSet.{u}),
        ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
          (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet)) p ∈ Γ ↔
        p ∈ cohenPSet M ∧
        ZFSet.pair (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet) p ∈
          ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
            (ZFSet.zfApp g (n : Ordinal.{u}).toZFSet)) (l : Ordinal.{u}).toZFSet)) ∧
      (∀ c₀ p : ZFSet.{u}, ZFSet.pair c₀ p ∈ Γ →
        ∃ (n l j : ℕ), p ∈ cohenPSet M ∧
          c₀ = ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
            (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet)) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let hrud := hzf.isRudimentaryClosed; let hcomp := hzf.satisfiesComprehension
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hωM := hzf.stOmg0_toZFSet_mem
  obtain ⟨hPM, _⟩ := cohenPSet_mem_and_cohenLeSet_mem hzf hΩ₂M
  let Ω0 := Ordinal.omega0.toZFSet
  let X3 := (Ω0.prod Ω0).prod Ω0
  have hX3M : X3 ∈ M := hrud.prod_mem (hrud.prod_mem hωM hωM) hωM
  obtain ⟨cf3, hcf3M, hcf3pf, hcf3dom, hcf3val⟩ := hzf.exists_checkName_func h0M hX3M
  have hChk3Eq : (ZFSet.iUnion fun x : X3 ↦ {ZFSet.checkName ∅ x.1}) = ZFSet.pfaRn cf3 := by
    ext c
    simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists, ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hcf3val x hx⟩
    · rintro ⟨x, hxc⟩
      have hxX : x ∈ X3 := hcf3dom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c, hxc⟩
      exact ⟨x, hxX, hcf3pf.2 x c _ hxc (hcf3val x hxX)⟩
  have hChk3M : ZFSet.pfaRn cf3 ∈ M := hzf.zfRan_mem hcf3M
  let hChkPairDef : M.StDef 2 (fun xs ↦ (xs 1).1 = ZFSet.checkName ∅ (xs 0).1) :=
    (isDef_isCheckName hzf).fix ⟨∅, h0M⟩
  let hVDotApp := stDef_pairPairMem_const hzf ⟨vDotAll, hvDotAllM⟩
  let Γ := ((ZFSet.pfaRn cf3).prod (cohenPSet M)).sep fun z ↦
    ∃ c p n l j nl nlj γn nγ v cj : M,
      n.1 ∈ Ω0 ∧ l.1 ∈ Ω0 ∧ j.1 ∈ Ω0 ∧
      z = ZFSet.pair c.1 p.1 ∧ p.1 ∈ cohenPSet M ∧
      nl.1 = ZFSet.pair n.1 l.1 ∧ nlj.1 = ZFSet.pair nl.1 j.1 ∧
      c.1 = ZFSet.checkName ∅ nlj.1 ∧
      ZFSet.pair n.1 γn.1 ∈ g ∧ nγ.1 = ZFSet.pair n.1 γn.1 ∧
      ZFSet.pair (ZFSet.pair nγ.1 l.1) v.1 ∈ vDotAll ∧
      cj.1 = ZFSet.checkName ∅ j.1 ∧ ZFSet.pair cj.1 p.1 ∈ v.1
  have hΓM : Γ ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem_const (n := 12) 8 ⟨Ω0, hωM⟩).and <|
        (StDef.of_mem_const (n := 12) 7 ⟨Ω0, hωM⟩).and <|
        (StDef.of_mem_const (n := 12) 6 ⟨Ω0, hωM⟩).and <|
        ((isDef_isPair htr).relabel (![10, 9, 11] : Fin 3 → Fin 12)).and <|
        (StDef.of_mem_const (n := 12) 9 ⟨cohenPSet M, hPM⟩).and <|
        ((isDef_isPair htr).relabel (![8, 7, 5] : Fin 3 → Fin 12)).and <|
        ((isDef_isPair htr).relabel (![5, 6, 4] : Fin 3 → Fin 12)).and <|
        (hChkPairDef.relabel (![4, 10] : Fin 2 → Fin 12)).and <|
        (ZFClass.stDef_pairMem_const htr (n := 12) ⟨g, hgM⟩ 8 3).and <|
        ((isDef_isPair htr).relabel (![8, 3, 2] : Fin 3 → Fin 12)).and <|
        (hVDotApp.relabel (![2, 7, 1] : Fin 3 → Fin 12)).and <|
        (hChkPairDef.relabel (![6, 0] : Fin 2 → Fin 12)).and <|
        ((isDef_pairMem htr).relabel (![0, 9, 1] : Fin 3 → Fin 12))).sep_mem
      htr hcomp (hrud.prod_mem hChk3M hPM)
  have hΓSub : Γ ⊆ (ZFSet.iUnion fun x : X3 ↦ {ZFSet.checkName ∅ x.1}).prod (cohenPSet M) := by
    rw [hChk3Eq]
    exact ZFSet.sep_subset
  refine ⟨Γ, hΓM, hΓSub, fun n l j p ↦ ?_, fun c₀ p hmem ↦ ?_⟩
  · have hnω := nat_toZFSet_mem_omega0 n
    have hlω := nat_toZFSet_mem_omega0 l
    have hjω := nat_toZFSet_mem_omega0 j
    let nZ := (n : Ordinal.{u}).toZFSet
    let lZ := (l : Ordinal.{u}).toZFSet
    let jZ := (j : Ordinal.{u}).toZFSet
    let nljZ := ZFSet.pair (ZFSet.pair nZ lZ) jZ
    let cZ := ZFSet.checkName ∅ nljZ
    constructor
    · intro hmem
      obtain ⟨_, c, p', n', l', j', nl, nlj, γn, nγ, v, cj,
        _, _, _, hzEq, hp'P, hnl, hnlj, hcEq, hng, hnγ, hnv, hcj, hvmem⟩ :=
        ZFSet.mem_sep.mp hmem
      obtain ⟨ec, ep⟩ := ZFSet.pair_injective hzEq
      have hnljEq : ZFSet.checkName ∅ nlj.1 = cZ := hcEq.symm.trans ec.symm
      have hP := isZFForcingPoset_cohen hzf hΩ₂M
      have hnljVal : nlj.1 = nljZ :=
        (forcesEq_checkName_iff hP hP.1).mp (hnljEq ▸ forcesEq_refl hP hP.1)
      obtain ⟨enl, ej⟩ := ZFSet.pair_injective (hnlj.symm.trans hnljVal)
      obtain ⟨en, el⟩ := ZFSet.pair_injective (hnl.symm.trans enl)
      have hγnEq : γn.1 = ZFSet.zfApp g nZ :=
        (zfApp_eq_of_isPartialFunc hgFunc.isPartialFunc (en ▸ hng)).symm
      have hvEq : v.1 =
          ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair nZ (ZFSet.zfApp g nZ)) lZ) := by
        have hnv' :
            ZFSet.pair (ZFSet.pair (ZFSet.pair nZ (ZFSet.zfApp g nZ)) lZ) v.1 ∈ vDotAll := by
          rw [hnγ, en, el, hγnEq] at hnv
          exact hnv
        exact (zfApp_eq_of_isPartialFunc hvDotAllFunc.isPartialFunc hnv').symm
      refine ⟨ep ▸ hp'P, ?_⟩
      rw [hcj, ej, hvEq, ← ep] at hvmem
      exact hvmem
    · rintro ⟨hpP, hvmem⟩
      have hnM := htr.mem_of_mem hωM hnω
      have hlM := htr.mem_of_mem hωM hlω
      have hjM := htr.mem_of_mem hωM hjω
      have hnlM : ZFSet.pair nZ lZ ∈ M := hrud.pair_mem hnM hlM
      have hnljM : nljZ ∈ M := hrud.pair_mem hnlM hjM
      have hcM : cZ ∈ M := hzf.checkName_mem h0M hnljM
      have hpM : p ∈ M := htr.mem_of_mem hPM hpP
      have hγnΩ : ZFSet.zfApp g nZ ∈ M.modelOmegaTwo.toZFSet := zfApp_mem_of_isFunc hgFunc hnω
      have hγnM := htr.mem_of_mem hΩ₂M hγnΩ
      have hnγM : ZFSet.pair nZ (ZFSet.zfApp g nZ) ∈ M := hrud.pair_mem hnM hγnM
      have hvP := zfApp_mem_of_isFunc hvDotAllFunc
        (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hγnΩ⟩, hlω⟩)
      have hvM := (mem_powersetIn_iff.mp hvP).2
      have hcjM := hzf.checkName_mem h0M hjM
      have hcRan : cZ ∈ ZFSet.pfaRn cf3 := by
        rw [← hChk3Eq, ZFSet.mem_iUnion]
        exact ⟨⟨nljZ, ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hlω⟩, hjω⟩⟩,
          ZFSet.mem_singleton.mpr rfl⟩
      exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hcRan, hpP⟩,
        ⟨cZ, hcM⟩, ⟨p, hpM⟩, ⟨nZ, hnM⟩, ⟨lZ, hlM⟩, ⟨jZ, hjM⟩, ⟨ZFSet.pair nZ lZ, hnlM⟩,
        ⟨nljZ, hnljM⟩, ⟨ZFSet.zfApp g nZ, hγnM⟩, ⟨ZFSet.pair nZ (ZFSet.zfApp g nZ), hnγM⟩,
        ⟨_, hvM⟩, ⟨ZFSet.checkName ∅ jZ, hcjM⟩, hnω, hlω, hjω, rfl, hpP, rfl, rfl, rfl,
        isFunc_pair_zfApp_mem hgFunc hnω, rfl,
        isFunc_pair_zfApp_mem hvDotAllFunc
          (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hγnΩ⟩, hlω⟩),
        rfl, hvmem⟩
  · have hprod := ZFSet.mem_prod.mp (hΓSub hmem)
    obtain ⟨c', hc', p', hp'P, hEq⟩ := hprod
    obtain ⟨ec, ep⟩ := ZFSet.pair_injective hEq
    obtain ⟨⟨x, hx⟩, hxc⟩ := ZFSet.mem_iUnion.mp hc'
    obtain ⟨nl, hnl, jZ, hjω, hxEq⟩ := ZFSet.mem_prod.mp hx
    obtain ⟨nZ, hnω, lZ, hlω, hnlEq⟩ := ZFSet.mem_prod.mp hnl
    obtain ⟨no, hno, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hnω
    obtain ⟨lo, hlo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hlω
    obtain ⟨jo, hjo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hjω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hno
    obtain ⟨l, rfl⟩ := Ordinal.lt_omega0.mp hlo
    obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp hjo
    rw [ec, ZFSet.mem_singleton.mp hxc, show (⟨x, hx⟩ : X3).1 = x from rfl, hxEq, hnlEq]
    exact ⟨n, l, j, ep ▸ hp'P, rfl⟩

private lemma forcesMem_singletonName_elim {pSet leSet one q x y : ZFSet.{u}}
    (hmem : ForcesMem pSet leSet q x (ZFSet.singletonName one y)) :
    ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
      ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ForcesEq pSet leSet s x y := by
  intro r hr hrq
  obtain ⟨s, hs, hsr, π, _, hπmem, _, _, hEq⟩ := hmem.2 r hr hrq
  rw [singletonName_eq, ZFSet.mem_singleton] at hπmem
  obtain ⟨rfl, _⟩ := ZFSet.pair_injective hπmem
  exact ⟨s, hs, hsr, hEq⟩

private lemma forcesMem_pfaUpairN_elim {pSet leSet one q x y z : ZFSet.{u}}
    (hmem : ForcesMem pSet leSet q x (ZFSet.pfaUpairN one y z)) :
    ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
      ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧
        (ForcesEq pSet leSet s x y ∨ ForcesEq pSet leSet s x z) := by
  intro r hr hrq
  obtain ⟨s, hs, hsr, π, _, hπmem, _, _, hEq⟩ := hmem.2 r hr hrq
  rw [pfaUpairN_eq, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hπmem
  rcases hπmem with hp1 | hp2
  · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp1; exact ⟨s, hs, hsr, .inl hEq⟩
  · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp2; exact ⟨s, hs, hsr, .inr hEq⟩

private lemma forcesMem_pfaPairN_elim {pSet leSet one q x y z : ZFSet.{u}}
    (hmem : ForcesMem pSet leSet q x (ZFSet.pfaPairN one y z)) :
    ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
      ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧
        (ForcesEq pSet leSet s x (ZFSet.singletonName one y) ∨
          ForcesEq pSet leSet s x (ZFSet.pfaUpairN one y z)) := by
  intro r hr hrq
  obtain ⟨s, hs, hsr, π, _, hπmem, _, _, hEq⟩ := hmem.2 r hr hrq
  rw [pfaPairN_eq, pfaUpairN_eq, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hπmem
  rcases hπmem with hp1 | hp2
  · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp1; exact ⟨s, hs, hsr, .inl hEq⟩
  · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp2; exact ⟨s, hs, hsr, .inr hEq⟩

/-- Left coordinate projection for forced equality of `pfaPairN` names. -/
theorem forcesEq_pfaPairN_left {pSet leSet one p a₁ b₁ a₂ b₂ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hEq : ForcesEq pSet leSet p (ZFSet.pfaPairN one a₁ b₁) (ZFSet.pfaPairN one a₂ b₂)) :
    ForcesEq pSet leSet p a₁ a₂ := by
  refine forcesEq_of_dense hP hp fun q hq hqp ↦ ?_
  have hmem_s1 : ForcesMem pSet leSet q (ZFSet.singletonName one a₁)
      (ZFSet.pfaPairN one a₁ b₁) :=
    forcesMem_of_pair_mem hP hq hP.1 (hP.2.2.2.2 q hq)
      (by rw [pfaPairN_eq, pfaUpairN_eq]; exact ZFSet.mem_insert_iff.mpr (.inl rfl))
  have hmem_s1' := ForcesMem.congr_right hP (ForcesEq.mono hP hq hqp hEq).1 hmem_s1
  obtain ⟨r₁, hr₁, hr₁q, h1 | h2⟩ := forcesMem_pfaPairN_elim hmem_s1' q hq (hP.2.2.1 q hq)
  · have hmem_a1 : ForcesMem pSet leSet r₁ a₁ (ZFSet.singletonName one a₁) :=
      forcesMem_of_pair_mem hP hr₁ hP.1 (hP.2.2.2.2 r₁ hr₁)
        (by rw [singletonName_eq]; exact ZFSet.mem_singleton.mpr rfl)
    obtain ⟨r₂, hr₂, hr₂r₁, hEq'⟩ := forcesMem_singletonName_elim
      (ForcesMem.congr_right hP h1.1 hmem_a1) r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, hEq'⟩
  · have hmem_a2 : ForcesMem pSet leSet r₁ a₂ (ZFSet.pfaUpairN one a₂ b₂) :=
      forcesMem_of_pair_mem hP hr₁ hP.1 (hP.2.2.2.2 r₁ hr₁)
        (by rw [pfaUpairN_eq]; exact ZFSet.mem_insert_iff.mpr (.inl rfl))
    obtain ⟨r₂, hr₂, hr₂r₁, hEq'⟩ := forcesMem_singletonName_elim
      (ForcesMem.congr_right hP h2.2 hmem_a2) r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, hEq'.symm⟩

/-- Right coordinate projection for forced equality of `pfaPairN` names. -/
theorem forcesEq_pfaPairN_right {pSet leSet one p a₁ b₁ a₂ b₂ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hEq : ForcesEq pSet leSet p (ZFSet.pfaPairN one a₁ b₁) (ZFSet.pfaPairN one a₂ b₂)) :
    ForcesEq pSet leSet p b₁ b₂ := by
  have ha := forcesEq_pfaPairN_left hP hp hEq
  refine forcesEq_of_dense hP hp fun q hq hqp ↦ ?_
  let u₁ := ZFSet.pfaUpairN one a₁ b₁
  let u₂ := ZFSet.pfaUpairN one a₂ b₂
  have hmem_u1 : ForcesMem pSet leSet q u₁ (ZFSet.pfaPairN one a₁ b₁) :=
    forcesMem_of_pair_mem hP hq hP.1 (hP.2.2.2.2 q hq)
      (by rw [pfaPairN_eq, pfaUpairN_eq]
          exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
  have hmem_u1' := ForcesMem.congr_right hP (ForcesEq.mono hP hq hqp hEq).1 hmem_u1
  obtain ⟨r₁, hr₁, hr₁q, h1 | h2⟩ := forcesMem_pfaPairN_elim hmem_u1' q hq (hP.2.2.1 q hq)
  · have hmem_b1 : ForcesMem pSet leSet r₁ b₁ u₁ :=
      forcesMem_of_pair_mem hP hr₁ hP.1 (hP.2.2.2.2 r₁ hr₁)
        (by dsimp only [u₁]; rw [pfaUpairN_eq]
            exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    obtain ⟨r₂, hr₂, hr₂r₁, hb1_a2⟩ := forcesMem_singletonName_elim
      (ForcesMem.congr_right hP h1.1 hmem_b1) r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    have hr₂p : ZFSet.pair r₂ p ∈ leSet :=
      hP.2.2.2.1 r₂ hr₂ q hq p hp (hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q) hqp
    have hmem_u2 : ForcesMem pSet leSet r₂ u₂ (ZFSet.pfaPairN one a₂ b₂) :=
      forcesMem_of_pair_mem hP hr₂ hP.1 (hP.2.2.2.2 r₂ hr₂)
        (by rw [pfaPairN_eq, pfaUpairN_eq]
            exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    have hmem_u2' := ForcesMem.congr_right hP (ForcesEq.mono hP hr₂ hr₂p hEq).2 hmem_u2
    obtain ⟨r₃, hr₃, hr₃r₂, h3 | h4⟩ := forcesMem_pfaPairN_elim hmem_u2' r₂ hr₂ (hP.2.2.1 r₂ hr₂)
    · have hmem_b2 : ForcesMem pSet leSet r₃ b₂ u₂ :=
        forcesMem_of_pair_mem hP hr₃ hP.1 (hP.2.2.2.2 r₃ hr₃)
          (by dsimp only [u₂]; rw [pfaUpairN_eq]
              exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
      obtain ⟨r₄, hr₄, hr₄r₃, hb2_a1⟩ := forcesMem_singletonName_elim
        (ForcesMem.congr_right hP h3.1 hmem_b2) r₃ hr₃ (hP.2.2.1 r₃ hr₃)
      have hr₄r₂ : ZFSet.pair r₄ r₂ ∈ leSet := hP.2.2.2.1 r₄ hr₄ r₃ hr₃ r₂ hr₂ hr₄r₃ hr₃r₂
      have hr₄p : ZFSet.pair r₄ p ∈ leSet := hP.2.2.2.1 r₄ hr₄ r₂ hr₂ p hp hr₄r₂ hr₂p
      have hr₄q : ZFSet.pair r₄ q ∈ leSet :=
        hP.2.2.2.1 r₄ hr₄ r₁ hr₁ q hq (hP.2.2.2.1 r₄ hr₄ r₂ hr₂ r₁ hr₁ hr₄r₂ hr₂r₁) hr₁q
      refine ⟨r₄, hr₄, hr₄q, ForcesEq.trans hP (ForcesEq.mono hP hr₄ hr₄r₂ hb1_a2)
        (ForcesEq.trans hP (ForcesEq.mono hP hr₄ hr₄p ha).symm hb2_a1.symm)⟩
    · have hmem_b2 : ForcesMem pSet leSet r₃ b₂ u₂ :=
        forcesMem_of_pair_mem hP hr₃ hP.1 (hP.2.2.2.2 r₃ hr₃)
          (by dsimp only [u₂]; rw [pfaUpairN_eq]
              exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
      obtain ⟨r₄, hr₄, hr₄r₃, hb2_a1 | hb2_b1⟩ := forcesMem_pfaUpairN_elim
        (ForcesMem.congr_right hP h4.1 hmem_b2) r₃ hr₃ (hP.2.2.1 r₃ hr₃)
      · have hr₄r₂ : ZFSet.pair r₄ r₂ ∈ leSet := hP.2.2.2.1 r₄ hr₄ r₃ hr₃ r₂ hr₂ hr₄r₃ hr₃r₂
        have hr₄p : ZFSet.pair r₄ p ∈ leSet := hP.2.2.2.1 r₄ hr₄ r₂ hr₂ p hp hr₄r₂ hr₂p
        have hr₄q : ZFSet.pair r₄ q ∈ leSet :=
          hP.2.2.2.1 r₄ hr₄ r₁ hr₁ q hq (hP.2.2.2.1 r₄ hr₄ r₂ hr₂ r₁ hr₁ hr₄r₂ hr₂r₁) hr₁q
        refine ⟨r₄, hr₄, hr₄q, ForcesEq.trans hP (ForcesEq.mono hP hr₄ hr₄r₂ hb1_a2)
          (ForcesEq.trans hP (ForcesEq.mono hP hr₄ hr₄p ha).symm hb2_a1.symm)⟩
      · have hr₄r₁ : ZFSet.pair r₄ r₁ ∈ leSet :=
          hP.2.2.2.1 r₄ hr₄ r₂ hr₂ r₁ hr₁ (hP.2.2.2.1 r₄ hr₄ r₃ hr₃ r₂ hr₂ hr₄r₃ hr₃r₂) hr₂r₁
        exact ⟨r₄, hr₄, hP.2.2.2.1 r₄ hr₄ r₁ hr₁ q hq hr₄r₁ hr₁q, hb2_b1.symm⟩
  · have hmem_b1 : ForcesMem pSet leSet r₁ b₁ u₁ :=
      forcesMem_of_pair_mem hP hr₁ hP.1 (hP.2.2.2.2 r₁ hr₁)
        (by dsimp only [u₁]; rw [pfaUpairN_eq]
            exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    obtain ⟨r₂, hr₂, hr₂r₁, hb1_a2 | hb1_b2⟩ := forcesMem_pfaUpairN_elim
      (ForcesMem.congr_right hP h2.1 hmem_b1) r₁ hr₁ (hP.2.2.1 r₁ hr₁)
    · have hmem_b2 : ForcesMem pSet leSet r₂ b₂ u₂ :=
        forcesMem_of_pair_mem hP hr₂ hP.1 (hP.2.2.2.2 r₂ hr₂)
          (by dsimp only [u₂]; rw [pfaUpairN_eq]
              exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
      have h2' := ForcesEq.mono hP hr₂ hr₂r₁ h2
      obtain ⟨r₃, hr₃, hr₃r₂, hb2_a1 | hb2_b1⟩ := forcesMem_pfaUpairN_elim
        (ForcesMem.congr_right hP h2'.2 hmem_b2) r₂ hr₂ (hP.2.2.1 r₂ hr₂)
      · have hr₃r₁ : ZFSet.pair r₃ r₁ ∈ leSet := hP.2.2.2.1 r₃ hr₃ r₂ hr₂ r₁ hr₁ hr₃r₂ hr₂r₁
        have hr₃q : ZFSet.pair r₃ q ∈ leSet := hP.2.2.2.1 r₃ hr₃ r₁ hr₁ q hq hr₃r₁ hr₁q
        have hr₃p : ZFSet.pair r₃ p ∈ leSet := hP.2.2.2.1 r₃ hr₃ q hq p hp hr₃q hqp
        exact ⟨r₃, hr₃, hr₃q, ForcesEq.trans hP (ForcesEq.mono hP hr₃ hr₃r₂ hb1_a2)
          (ForcesEq.trans hP (ForcesEq.mono hP hr₃ hr₃p ha).symm hb2_a1.symm)⟩
      · have hr₃r₁ : ZFSet.pair r₃ r₁ ∈ leSet := hP.2.2.2.1 r₃ hr₃ r₂ hr₂ r₁ hr₁ hr₃r₂ hr₂r₁
        exact ⟨r₃, hr₃, hP.2.2.2.1 r₃ hr₃ r₁ hr₁ q hq hr₃r₁ hr₁q, hb2_b1.symm⟩
    · exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, hb1_b2⟩

/-- Syntactic equivalence between forcing `tripleInSetBForm ň ľ π Γ` and `ForcesMem` into
the curried nice name `vDot` whenever `Γ` encodes the `(n, l)`-slice `vDot` in `cohenPSet M`. -/
theorem forces_tripleInSetBForm_iff_vDot {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M) {q Γ vDot : ZFSet.{u}} (hq : q ∈ cohenPSet M)
    (hΓSub : ∀ c₀ p : ZFSet.{u}, ZFSet.pair c₀ p ∈ Γ →
      ∃ (n' l' j' : ℕ), p ∈ cohenPSet M ∧
        c₀ = ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n' : Ordinal.{u}).toZFSet
          (l' : Ordinal.{u}).toZFSet) (j' : Ordinal.{u}).toZFSet))
    {n l : ℕ}
    (hΓIff : ∀ (j : ℕ) (p : ZFSet.{u}),
      ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
        (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet)) p ∈ Γ ↔
      p ∈ cohenPSet M ∧ ZFSet.pair (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet) p ∈ vDot)
    (hvDotSub : vDot ⊆ (checkNameOmegaSet.{u}).prod (cohenPSet M))
    {α : Type*} {k : ℕ} (tn tl tj tΓ : Language.set.Term (α ⊕ Fin k))
    (v : α → ZFSet.{u}) (xs : Fin k → ZFSet.{u})
    (hn : evalSetTerm tn v xs = ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet)
    (hl : evalSetTerm tl v xs = ZFSet.checkName ∅ (l : Ordinal.{u}).toZFSet)
    (htΓ : evalSetTerm tΓ v xs = Γ)
    (hπM : evalSetTerm tj v xs ∈ M) :
    PfaForces M (cohenPSet M) (cohenLeSet M) q (tripleInSetBForm tn tl tj tΓ) v xs ↔
      ForcesMem (cohenPSet M) (cohenLeSet M) q (evalSetTerm tj v xs) vDot := by
  let hrud := hM.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hωM := hM.stOmg0_toZFSet_mem
  have hnM : (n : Ordinal.{u}).toZFSet ∈ M :=
    hM.isTransitiveClass.mem_of_mem hωM (nat_toZFSet_mem_omega0 n)
  have hlM : (l : Ordinal.{u}).toZFSet ∈ M :=
    hM.isTransitiveClass.mem_of_mem hωM (nat_toZFSet_mem_omega0 l)
  have hP := isZFForcingPoset_cohen hM hΩ₂M
  rw [forces_tripleInSetBForm_iff hM hP h0M hnM hlM hq tn tl tj tΓ v xs hn hl hπM, htΓ]
  set π := evalSetTerm tj v xs
  let nZ := (n : Ordinal.{u}).toZFSet
  let lZ := (l : Ordinal.{u}).toZFSet
  let nlChk := ZFSet.checkName ∅ (ZFSet.pair nZ lZ)
  have hnlChkM : nlChk ∈ M := hM.checkName_mem h0M (hrud.pair_mem hnM hlM)
  constructor
  · intro hmem
    refine forcesMem_of_dense hP hq fun r hr hrq ↦ ?_
    obtain ⟨r₁, hr₁, hr₁r, c₀, p', hc₀p', _, hr₁p', hEq⟩ := hmem.2 r hr hrq
    obtain ⟨n', l', j', hp'P, rfl⟩ := hΓSub c₀ p' hc₀p'
    rw [ZFSet.checkName_pair (a := ZFSet.pair (n' : Ordinal.{u}).toZFSet
      (l' : Ordinal.{u}).toZFSet) (b := (j' : Ordinal.{u}).toZFSet)] at hEq
    have hnlEq := forcesEq_pfaPairN_left hP hr₁ hEq
    rw [forcesEq_checkName_iff hP hr₁] at hnlEq
    obtain ⟨en, el⟩ := ZFSet.pair_injective hnlEq
    have hnEq : n = n' := Nat.cast_injective (Ordinal.toZFSet_injective en)
    have hlEq : l = l' := Nat.cast_injective (Ordinal.toZFSet_injective el)
    subst hnEq hlEq
    have hπEq := forcesEq_pfaPairN_right hP hr₁ hEq
    have hvmem := ((hΓIff j' p').mp hc₀p').2
    exact ⟨r₁, hr₁, hr₁r, ForcesMem.congr_left hP hπEq.symm
      (forcesMem_of_pair_mem hP hr₁ hp'P hr₁p' hvmem)⟩
  · intro hmem
    refine forcesMem_of_dense hP hq fun r hr hrq ↦ ?_
    obtain ⟨r₁, hr₁, hr₁r, c₁, p', hc₁p', _, hr₁p', hEq⟩ := hmem.2 r hr hrq
    obtain ⟨hc₁Chk, hp'P⟩ := ZFSet.pair_mem_prod.mp (hvDotSub hc₁p')
    obtain ⟨j', rfl⟩ := (mem_checkNameOmegaSet_iff c₁).mp hc₁Chk
    have hj'M : (j' : Ordinal.{u}).toZFSet ∈ M :=
      hM.isTransitiveClass.mem_of_mem hωM (nat_toZFSet_mem_omega0 j')
    have hj'ChkM : ZFSet.checkName ∅ (j' : Ordinal.{u}).toZFSet ∈ M := hM.checkName_mem h0M hj'M
    have hΓmem := (hΓIff j' p').mpr ⟨hp'P, hc₁p'⟩
    let w := ZFSet.pfaPairN ∅ nlChk π
    have hwM : w ∈ M := hrud.pfa_pairN_mem h0M hnlChkM hπM
    have hpair1 : PfaForces M (cohenPSet M) (cohenLeSet M) r₁
        (isPairBForm (Term.var (.inr 0)) (Term.var (.inr 1)) (Term.var (.inr 2)))
        Empty.elim ![nlChk, π, w] :=
      (forces_isPairBForm_iff hM hP h0M hr₁ (Term.var (.inr 0)) (Term.var (.inr 1))
        (Term.var (.inr 2)) Empty.elim ![nlChk, π, w]
        (by simpa using hnlChkM) (by simpa using hπM) (by simpa using hwM)).mpr
        (by simpa [w] using forcesEq_refl hP hr₁)
    have hpair2 := PfaForces.congr_eq hP (v' := Empty.elim)
      (xs' := ![nlChk, ZFSet.checkName ∅ (j' : Ordinal.{u}).toZFSet, w])
      (fun e ↦ e.elim) (fun i ↦ by
      fin_cases i
      · exact forcesEq_refl hP hr₁
      · exact hEq
      · exact forcesEq_refl hP hr₁) hpair1
    have hEq2 := (forces_isPairBForm_iff hM hP h0M hr₁ (Term.var (.inr 0)) (Term.var (.inr 1))
      (Term.var (.inr 2)) Empty.elim ![nlChk, ZFSet.checkName ∅ (j' : Ordinal.{u}).toZFSet, w]
      (by simpa using hnlChkM) (by simpa using hj'ChkM) (by simpa using hwM)).mp hpair2
    simp only [evalSetTerm_var_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, w] at hEq2
    rw [← ZFSet.checkName_pair] at hEq2
    exact ⟨r₁, hr₁, hr₁r, ForcesMem.congr_left hP hEq2.symm
      (forcesMem_of_pair_mem hP hr₁ hp'P hr₁p' hΓmem)⟩

/-- Bounded universal quantifier over `Term.var (.inl cA)` in `Language.set`. -/
def bdAllIn {α : Type*} (cA : α) {k : ℕ} (φ : Language.set.BoundedFormula α (k + 1)) :
    Language.set.BoundedFormula α k :=
  (((Term.var (Sum.inr (Fin.last k))).bdMem (Term.var (Sum.inl cA))).imp φ).all

/-- Bounded existential quantifier over `Term.var (.inl cA)` in `Language.set`. -/
def bdExIn {α : Type*} (cA : α) {k : ℕ} (φ : Language.set.BoundedFormula α (k + 1)) :
    Language.set.BoundedFormula α k :=
  (((Term.var (Sum.inr (Fin.last k))).bdMem (Term.var (Sum.inl cA))) ⊓ φ).ex

/-- Bounded formula asserting `t₁ ≤ t₂` on von Neumann ordinals (`t₁ = t₂ ∨ t₁ ∈ t₂`). -/
def natLeBForm {α : Type*} {k : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin k)) :
    Language.set.BoundedFormula α k :=
  (t₁.bdEqual t₂) ⊔ (t₁.bdMem t₂)

/-- Bounded formula asserting `∀ j ∈ cω, j ∈ tc₀ ↔ tripleInSetBForm tn tl j (var (.inl cΓ))`. -/
def tripleMatchBForm {α : Type*} (cω cΓ : α) {k : ℕ}
    (tn tl tc₀ : Language.set.Term (α ⊕ Fin k)) : Language.set.BoundedFormula α k :=
  let lift := Term.relabel (Sum.map id (Fin.castSucc (n := k)))
  let j := Term.var (Sum.inr (Fin.last k))
  bdAllIn cω ((j.bdMem (lift tc₀)).iff
    (tripleInSetBForm (lift tn) (lift tl) j (Term.var (Sum.inl cΓ))))

/-- Realization of `bdAllIn` inside any `ZFClass` model. -/
theorem realize_bdAllIn {N : ZFClass.{u}}
    {α : Type*} (cA : α) {k : ℕ} (φ : Language.set.BoundedFormula α (k + 1))
    (v : α → N) (xs : Fin k → N) :
    (bdAllIn cA φ).Realize v xs ↔
      ∀ a : N, a.1 ∈ (v cA).1 → φ.Realize v (Fin.snoc xs a) := by
  simp [bdAllIn, Term.realize_bdMem]

/-- Realization of `bdExIn` inside any `ZFClass` model. -/
theorem realize_bdExIn {N : ZFClass.{u}}
    {α : Type*} (cA : α) {k : ℕ} (φ : Language.set.BoundedFormula α (k + 1))
    (v : α → N) (xs : Fin k → N) :
    (bdExIn cA φ).Realize v xs ↔
      ∃ a : N, a.1 ∈ (v cA).1 ∧ φ.Realize v (Fin.snoc xs a) := by
  simp [bdExIn, Term.realize_bdMem]

/-- Realization of `natLeBForm` in any `ZFClass` model. -/
theorem realize_natLeBForm {N : ZFClass.{u}} {α : Type*} {k : ℕ}
    (t₁ t₂ : Language.set.Term (α ⊕ Fin k)) (v : α → N) (xs : Fin k → N)
    {a b : ℕ} (h1 : (t₁.realize (Sum.elim v xs)).1 = (a : Ordinal.{u}).toZFSet)
    (h2 : (t₂.realize (Sum.elim v xs)).1 = (b : Ordinal.{u}).toZFSet) :
    (natLeBForm t₁ t₂).Realize v xs ↔ a ≤ b := by
  simp only [natLeBForm, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    Term.realize_bdMem]
  change (t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) ∨
    (t₁.realize (Sum.elim v xs)).1 ∈ (t₂.realize (Sum.elim v xs)).1) ↔ a ≤ b
  rw [Subtype.ext_iff, h1, h2]
  constructor
  · rintro (hEq | hmem)
    · exact le_of_eq (Nat.cast_injective (Ordinal.toZFSet_injective hEq))
    · exact le_of_lt (Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hmem))
  · intro hab
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact .inl rfl
    · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))

/-- Realization of `tripleMatchBForm` in any transitive `ZF`-model. -/
theorem realize_tripleMatchBForm {N : ZFClass.{u}} (hN : N.IsZFModel)
    {α : Type*} (cω cΓ : α) {k : ℕ} (tn tl tc₀ : Language.set.Term (α ⊕ Fin k))
    (v : α → N) (xs : Fin k → N) :
    (tripleMatchBForm cω cΓ tn tl tc₀).Realize v xs ↔
      ∀ j : N, j.1 ∈ (v cω).1 →
        (j.1 ∈ (tc₀.realize (Sum.elim v xs)).1 ↔
          ZFSet.pair (ZFSet.pair (tn.realize (Sum.elim v xs)).1 (tl.realize (Sum.elim v xs)).1)
            j.1 ∈ (v cΓ).1) := by
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin k)) (a : N),
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs a)) =
        t.realize (Sum.elim v xs) := by
    intro t a; cases t with | var z => cases z <;> simp | func f _ => exact Empty.elim f
  simp only [tripleMatchBForm, bdAllIn, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, Term.realize_bdMem, realize_tripleInSetBForm hN, hlift,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.snoc_last]
  rfl

/-- Eliminator for `PfaForces` of `bdAllIn` at a concrete ground/model witness `τ ∈ M`. -/
theorem pfaForces_bdAllIn_elim {M : ZFClass.{u}} {pSet leSet one s : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {α : Type*} (cA : α) {k : ℕ}
    {φ : Language.set.BoundedFormula α (k + 1)} {v : α → ZFSet.{u}} {xs : Fin k → ZFSet.{u}}
    (hall : PfaForces M pSet leSet s (bdAllIn cA φ) v xs)
    {τ : ZFSet.{u}} (hτM : τ ∈ M) (hmem : ForcesMem pSet leSet s τ (v cA)) :
    PfaForces M pSet leSet s φ v (Fin.snoc xs τ) := by
  rw [bdAllIn, pfa_all] at hall
  have hmemF : PfaForces M pSet leSet s
      ((Term.var (Sum.inr (Fin.last k))).bdMem (Term.var (Sum.inl cA))) v (Fin.snoc xs τ) := by
    simpa [pfa_bdMem] using hmem
  exact ((pfa_imp _ _ _ _).mp (hall.2 τ hτM)).2 s hall.1 (hP.2.2.1 s hall.1) hmemF

/-- Forcing `natLeBForm` on check names of natural numbers `a ≤ b`. -/
theorem forces_natLeBForm_checkName {M : ZFClass.{u}} {pSet leSet one s : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hs : s ∈ pSet)
    {α : Type*} {k : ℕ} (t₁ t₂ : Language.set.Term (α ⊕ Fin k))
    (v : α → ZFSet.{u}) (xs : Fin k → ZFSet.{u})
    {a b : ℕ} (h1 : evalSetTerm t₁ v xs = ZFSet.checkName one (a : Ordinal.{u}).toZFSet)
    (h2 : evalSetTerm t₂ v xs = ZFSet.checkName one (b : Ordinal.{u}).toZFSet) (hab : a ≤ b) :
    PfaForces M pSet leSet s (natLeBForm t₁ t₂) v xs := by
  rw [natLeBForm, pfa_sup_iff hP]
  refine ⟨hs, fun q hq _ ↦ ⟨q, hq, hP.2.2.1 q hq, ?_⟩⟩
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact .inl (by simp only [Term.bdEqual, pfa_equal, h1, h2]; exact forcesEq_refl hP hq)
  · refine .inr (by
      rw [pfa_bdMem, h1, h2]
      exact (forcesMem_checkName_iff hP hq).mpr
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)))

/-- If `p` forces `∃ c₀ ∈ ω̌, tripleMatchBForm cω cΓ ň ľ c₀`, then `p` forces `vDot ∈ ω̌`. -/
theorem forces_vDot_mem_omega_of_tripleMatch {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M) {p Γ vDot : ZFSet.{u}}
    (hΓSub : ∀ c₀ p' : ZFSet.{u}, ZFSet.pair c₀ p' ∈ Γ →
      ∃ (n' l' j' : ℕ), p' ∈ cohenPSet M ∧
        c₀ = ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n' : Ordinal.{u}).toZFSet
          (l' : Ordinal.{u}).toZFSet) (j' : Ordinal.{u}).toZFSet))
    {n l : ℕ}
    (hΓIff : ∀ (j : ℕ) (p' : ZFSet.{u}),
      ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
        (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet)) p' ∈ Γ ↔
      p' ∈ cohenPSet M ∧ ZFSet.pair (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet) p' ∈ vDot)
    (hvDotM : vDot ∈ M) (hvDotSub : vDot ⊆ (checkNameOmegaSet.{u}).prod (cohenPSet M))
    {α : Type*} (cω cΓ : α) {k : ℕ} (tn tl : Language.set.Term (α ⊕ Fin k))
    (v : α → ZFSet.{u}) (xs : Fin k → ZFSet.{u})
    (hcω : v cω = ZFSet.checkName ∅ Ordinal.omega0.toZFSet) (hcΓ : v cΓ = Γ)
    (hn : evalSetTerm tn v xs = ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet)
    (hl : evalSetTerm tl v xs = ZFSet.checkName ∅ (l : Ordinal.{u}).toZFSet)
    (hp : p ∈ cohenPSet M)
    (hfor : PfaForces M (cohenPSet M) (cohenLeSet M) p
      (bdExIn cω (tripleMatchBForm cω cΓ
        (tn.relabel (Sum.map id Fin.castSucc))
        (tl.relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last k))))) v xs) :
    ForcesMem (cohenPSet M) (cohenLeSet M) p vDot (ZFSet.checkName ∅ Ordinal.omega0.toZFSet) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hωM := hM.stOmg0_toZFSet_mem
  have hP := isZFForcingPoset_cohen hM hΩ₂M
  have hlift : ∀ {m : ℕ} (t : Language.set.Term (α ⊕ Fin m)) (ys : Fin m → ZFSet.{u})
      (τ : ZFSet.{u}),
      evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc ys τ) = evalSetTerm t v ys := by
    intro m t ys τ; cases t with | var z => cases z <;> simp | func f _ => exact Empty.elim f
  refine forcesMem_of_dense hP hp fun q hq hqp ↦ ?_
  rw [bdExIn, pfa_ex_iff] at hfor
  obtain ⟨r₁, hr₁, hr₁q, τ, hτM, hinf⟩ := hfor.2 q hq hqp
  rw [pfa_inf_iff hP, pfa_bdMem, evalSetTerm_var_inr, Fin.snoc_last, evalSetTerm_var_inl,
    hcω] at hinf
  obtain ⟨r₂, hr₂, hr₂r₁, y, hyω, hτEq⟩ := forcesMem_checkName_left hinf.1 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
  have hyM : y ∈ M := htr.mem_of_mem hωM hyω
  have hyChkM : ZFSet.checkName ∅ y ∈ M := hM.checkName_mem h0M hyM
  have hmatch := PfaForces.congr_eq hP (v' := v) (xs' := Fin.snoc xs (ZFSet.checkName ∅ y))
    (fun _ ↦ forcesEq_refl hP hr₂) (fun i ↦ Fin.lastCases (by simpa using hτEq)
      (fun j ↦ by simp only [Fin.snoc_castSucc]; exact forcesEq_refl hP hr₂) i)
    (hinf.2.mono hP hr₂ hr₂r₁)
  have hvEq : ForcesEq (cohenPSet M) (cohenLeSet M) r₂ vDot (ZFSet.checkName ∅ y) := by
    rw [forcesEq_iff_forall_forcesMem htr hP hvDotM hyChkM hr₂]
    intro π hπM s hs hsr₂
    constructor
    · intro hmem
      refine forcesMem_of_dense hP hs fun t ht hts ↦ ?_
      obtain ⟨t', ht', ht't, c₁, p', hc₁p', _, ht'p', hπEq⟩ := hmem.2 t ht hts
      obtain ⟨hc₁Chk, hp'P⟩ := ZFSet.pair_mem_prod.mp (hvDotSub hc₁p')
      obtain ⟨j, rfl⟩ := (mem_checkNameOmegaSet_iff c₁).mp hc₁Chk
      have hjω := nat_toZFSet_mem_omega0 j
      have hjM := htr.mem_of_mem hωM hjω
      have hjChkM := hM.checkName_mem h0M hjM
      have ht'r₂ := hP.2.2.2.1 t' ht' t ht r₂ hr₂ ht't (hP.2.2.2.1 t ht s hs r₂ hr₂ hts hsr₂)
      have hjMemV : ForcesMem (cohenPSet M) (cohenLeSet M) t'
          (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet) vDot :=
        forcesMem_of_pair_mem hP ht' hp'P ht'p' hc₁p'
      have hjTriple : PfaForces M (cohenPSet M) (cohenLeSet M) t'
          (tripleMatchBForm cω cΓ (tn.relabel (Sum.map id Fin.castSucc))
            (tl.relabel (Sum.map id Fin.castSucc)) (Term.var (.inr (Fin.last k))))
          v (Fin.snoc xs (ZFSet.checkName ∅ y)) := hmatch.mono hP ht' ht'r₂
      rw [tripleMatchBForm] at hjTriple
      have hjIff := pfaForces_bdAllIn_elim hP cω hjTriple hjChkM
        (by rw [hcω]; exact (forcesMem_checkName_iff hP ht').mpr hjω)
      simp only [BoundedFormula.iff, pfa_inf_iff hP, pfa_imp, pfa_bdMem,
        evalSetTerm_var_inr, Fin.snoc_last] at hjIff
      have htri : PfaForces M (cohenPSet M) (cohenLeSet M) t'
          (tripleInSetBForm ((tn.relabel (Sum.map id Fin.castSucc)).relabel
              (Sum.map id Fin.castSucc))
            ((tl.relabel (Sum.map id Fin.castSucc)).relabel (Sum.map id Fin.castSucc))
            (Term.var (.inr (Fin.last (k + 1)))) (Term.var (.inl cΓ)))
          v (Fin.snoc (Fin.snoc xs (ZFSet.checkName ∅ y))
            (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet)) :=
        (forces_tripleInSetBForm_iff_vDot hM hΩ₂M ht' hΓSub hΓIff hvDotSub _ _ _ _ v
          (Fin.snoc (Fin.snoc xs (ZFSet.checkName ∅ y))
            (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet))
          (by rw [hlift, hlift, hn]) (by rw [hlift, hlift, hl])
          (by simpa using hcΓ) (by simpa using hjChkM)).mpr
          (by simpa using hjMemV)
      have hjMemY := hjIff.2.2 t' ht' (hP.2.2.1 t' ht') htri
      rw [hlift, evalSetTerm_var_inr, Fin.snoc_last] at hjMemY
      exact ⟨t', ht', ht't, ForcesMem.congr_left hP hπEq.symm hjMemY⟩
    · intro hmem
      refine forcesMem_of_dense hP hs fun t ht hts ↦ ?_
      obtain ⟨t', ht', ht't, u, huy, hπEq⟩ := forcesMem_checkName_left hmem t ht hts
      obtain ⟨yo, hyo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyω
      obtain ⟨uo, huo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp huy
      have huω : uo.toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (huo.trans hyo)
      have huM := htr.mem_of_mem hωM huω
      have huChkM := hM.checkName_mem h0M huM
      have ht'r₂ := hP.2.2.2.1 t' ht' t ht r₂ hr₂ ht't (hP.2.2.2.1 t ht s hs r₂ hr₂ hts hsr₂)
      have huIff := pfaForces_bdAllIn_elim hP cω (hmatch.mono hP ht' ht'r₂) huChkM
        (by rw [hcω]; exact (forcesMem_checkName_iff hP ht').mpr huω)
      simp only [BoundedFormula.iff, pfa_inf_iff hP, pfa_imp, pfa_bdMem,
        evalSetTerm_var_inr, Fin.snoc_last] at huIff
      have htri := huIff.1.2 t' ht' (hP.2.2.1 t' ht') (by
        rw [hlift, evalSetTerm_var_inr, Fin.snoc_last]
        exact (forcesMem_checkName_iff hP ht').mpr huy)
      have huMemV := (forces_tripleInSetBForm_iff_vDot hM hΩ₂M ht' hΓSub hΓIff hvDotSub _ _ _ _ v
        (Fin.snoc (Fin.snoc xs (ZFSet.checkName ∅ yo.toZFSet)) (ZFSet.checkName ∅ uo.toZFSet))
        (by rw [hlift, hlift, hn]) (by rw [hlift, hlift, hl])
        (by simpa using hcΓ) (by simpa using huChkM)).mp htri
      simp only [evalSetTerm_var_inr, Fin.snoc_last] at huMemV
      exact ⟨t', ht', ht't, ForcesMem.congr_left hP hπEq.symm huMemV⟩
  exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q,
    ForcesMem.congr_left hP hvEq.symm ((forcesMem_checkName_iff hP hr₂).mpr hyω)⟩

/-- If `s` forces `c₀̌ = vDot`, then `s` forces `tripleMatchBForm cω cΓ ň ľ c₀̌`. -/
theorem forces_tripleMatch_of_eq_nat {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂M : M.modelOmegaTwo.toZFSet ∈ M) {s Γ vDot : ZFSet.{u}} (hs : s ∈ cohenPSet M)
    (hΓSub : ∀ c₀ p' : ZFSet.{u}, ZFSet.pair c₀ p' ∈ Γ →
      ∃ (n' l' j' : ℕ), p' ∈ cohenPSet M ∧
        c₀ = ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n' : Ordinal.{u}).toZFSet
          (l' : Ordinal.{u}).toZFSet) (j' : Ordinal.{u}).toZFSet))
    {n l c₀ : ℕ}
    (hΓIff : ∀ (j : ℕ) (p' : ZFSet.{u}),
      ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
        (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet)) p' ∈ Γ ↔
      p' ∈ cohenPSet M ∧ ZFSet.pair (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet) p' ∈ vDot)
    (hvDotSub : vDot ⊆ (checkNameOmegaSet.{u}).prod (cohenPSet M))
    (hEq : ForcesEq (cohenPSet M) (cohenLeSet M) s
      (ZFSet.checkName ∅ (c₀ : Ordinal.{u}).toZFSet) vDot)
    {α : Type*} (cω cΓ : α) {k : ℕ} (tn tl tc₀ : Language.set.Term (α ⊕ Fin k))
    (v : α → ZFSet.{u}) (xs : Fin k → ZFSet.{u})
    (hcΓ : v cΓ = Γ)
    (hn : evalSetTerm tn v xs = ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet)
    (hl : evalSetTerm tl v xs = ZFSet.checkName ∅ (l : Ordinal.{u}).toZFSet)
    (hc₀ : evalSetTerm tc₀ v xs = ZFSet.checkName ∅ (c₀ : Ordinal.{u}).toZFSet) :
    PfaForces M (cohenPSet M) (cohenLeSet M) s (tripleMatchBForm cω cΓ tn tl tc₀) v xs := by
  have hP := isZFForcingPoset_cohen hM hΩ₂M
  have hlift : ∀ (t : Language.set.Term (α ⊕ Fin k)) (τ : ZFSet.{u}),
      evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs τ) = evalSetTerm t v xs := by
    intro t τ; cases t with | var z => cases z <;> simp | func f _ => exact Empty.elim f
  rw [tripleMatchBForm, bdAllIn, pfa_all]
  refine ⟨hs, fun τ hτM ↦ ?_⟩
  rw [pfa_imp]
  refine ⟨hs, fun q hq hqs _ ↦ ?_⟩
  simp only [BoundedFormula.iff, pfa_inf_iff hP, pfa_imp, pfa_bdMem,
    evalSetTerm_var_inr, Fin.snoc_last, hlift, hc₀]
  refine ⟨⟨hq, fun r hr hrq hmem ↦ ?_⟩, ⟨hq, fun r hr hrq htri ↦ ?_⟩⟩
  · have hrs := hP.2.2.2.1 r hr q hq s hs hrq hqs
    have hmemV := ForcesMem.congr_right hP (ForcesEq.mono hP hr hrs hEq).1 hmem
    exact (forces_tripleInSetBForm_iff_vDot hM hΩ₂M hr hΓSub hΓIff hvDotSub _ _ _ _ v
      (Fin.snoc xs τ) ((hlift tn τ).trans hn) ((hlift tl τ).trans hl)
      (by simpa using hcΓ) (by simpa using hτM)).mpr (by simpa using hmemV)
  · have hrs := hP.2.2.2.1 r hr q hq s hs hrq hqs
    have hmemV := (forces_tripleInSetBForm_iff_vDot hM hΩ₂M hr hΓSub hΓIff hvDotSub _ _ _ _ v
      (Fin.snoc xs τ) ((hlift tn τ).trans hn) ((hlift tl τ).trans hl)
      (by simpa using hcΓ) (by simpa using hτM)).mp htri
    simp only [evalSetTerm_var_inr, Fin.snoc_last] at hmemV
    exact ForcesMem.congr_right hP (ForcesEq.mono hP hr hrs hEq).2 hmemV

/-- Exact evaluation of `vDotAll(⟨⟨n, α⟩, l⟩)` in `M[G]` as `(c n α l : Ordinal.{u}).toZFSet`. -/
theorem nameVal_vDotAll_eq {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hGen : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G)
    {c : ℕ → OmegaTwoIdx M → ℕ → ℕ} {F_big CurryF vDotAll : ZFSet.{u}}
    (hCurryF_iff : ∀ u ∈ (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod
        Ordinal.omega0.toZFSet,
      ∀ j ∈ Ordinal.omega0.toZFSet, ∀ A,
        ZFSet.pair j A ∈ ZFSet.zfApp CurryF u ↔ ZFSet.pair (ZFSet.pair u j) A ∈ F_big)
    (hvDotAll_eq : ∀ u ∈ (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod
        Ordinal.omega0.toZFSet,
      ZFSet.zfApp vDotAll u =
        niceSubName ∅ Ordinal.omega0.toZFSet (cohenPSet M) (ZFSet.zfApp CurryF u))
    (hF_big_val : ∀ (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ) (j : ZFSet.{u}),
      j ∈ Ordinal.omega0.toZFSet →
        ((∃ A, ZFSet.pair (ZFSet.pair (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
          (l : Ordinal.{u}).toZFSet) j) A ∈ F_big ∧ ∃ p ∈ A, p ∈ G) ↔
        j ∈ (c n α l : Ordinal.{u}).toZFSet))
    (n : ℕ) (α : OmegaTwoIdx M) (l : ℕ) :
    ZFSet.nameVal G (ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1)
      (l : Ordinal.{u}).toZFSet)) = (c n α l : Ordinal.{u}).toZFSet := by
  let u := ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet α.1) (l : Ordinal.{u}).toZFSet
  have hu : u ∈ (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod
      Ordinal.omega0.toZFSet :=
    ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, α.2⟩,
      nat_toZFSet_mem_omega0 l⟩
  rw [hvDotAll_eq u hu]
  ext j
  rw [nameVal_niceSubName_iff hGen.2.1 hGen.1]
  constructor
  · rintro ⟨hjω, A, hjA, p, hpA, hpG⟩
    exact (hF_big_val n α l j hjω).mp ⟨A, (hCurryF_iff u hu j hjω A).mp hjA, p, hpA, hpG⟩
  · intro hjc
    obtain ⟨k, _, rfl⟩ := mem_nat_toZFSet_iff.mp hjc
    have hkω := nat_toZFSet_mem_omega0 k
    obtain ⟨A, hFA, p, hpA, hpG⟩ := (hF_big_val n α l _ hkω).mpr hjc
    exact ⟨hkω, A, (hCurryF_iff u hu _ hkω A).mpr hFA, p, hpA, hpG⟩

/-- Exact evaluation of the ground-model bundle `Γ` in `M[G]`:
`⟨⟨n, l⟩, j⟩ ∈ nameVal G Γ ↔ j < c n (γ n) l`. -/
theorem nameVal_build_gamma {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    (hGen : M.IsGenericFilter (cohenPSet M) (cohenLeSet M) ∅ G)
    {c : ℕ → OmegaTwoIdx M → ℕ → ℕ} {γ : ℕ → OmegaTwoIdx M}
    {vDotAll g Γ : ZFSet.{u}}
    (hvDotAllFunc : ZFSet.IsFunc
      ((Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).prod Ordinal.omega0.toZFSet)
      (M.powersetIn ((checkNameOmegaSet.{u}).prod (cohenPSet M))) vDotAll)
    (hgApp : ∀ n : ℕ, ZFSet.zfApp g (n : Ordinal.{u}).toZFSet = (γ n).1)
    (hΓIff : ∀ (n l j : ℕ) (p : ZFSet.{u}),
      ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
        (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet)) p ∈ Γ ↔
      p ∈ cohenPSet M ∧
      ZFSet.pair (ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet) p ∈
        ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
          (ZFSet.zfApp g (n : Ordinal.{u}).toZFSet)) (l : Ordinal.{u}).toZFSet))
    (hΓSub : ∀ c₀ p : ZFSet.{u}, ZFSet.pair c₀ p ∈ Γ →
      ∃ (n l j : ℕ), p ∈ cohenPSet M ∧
        c₀ = ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
          (l : Ordinal.{u}).toZFSet) (j : Ordinal.{u}).toZFSet))
    (hvVal : ∀ (n l : ℕ),
      ZFSet.nameVal G (ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
        (γ n).1) (l : Ordinal.{u}).toZFSet)) = (c n (γ n) l : Ordinal.{u}).toZFSet) :
    ∀ z : ZFSet.{u}, z ∈ ZFSet.nameVal G Γ ↔
      ∃ (n l j : ℕ), j < c n (γ n) l ∧
        z = ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet (l : Ordinal.{u}).toZFSet)
          (j : Ordinal.{u}).toZFSet := by
  intro z
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨σ, p, hpG, hmem, rfl⟩
    obtain ⟨n, l, j, _, rfl⟩ := hΓSub σ p hmem
    rw [ZFSet.nameVal_checkName hGen.2.1]
    have hvmem := ((hΓIff n l j p).mp hmem).2
    rw [hgApp n] at hvmem
    have hjVal : (j : Ordinal.{u}).toZFSet ∈ (c n (γ n) l : Ordinal.{u}).toZFSet := by
      rw [← hvVal n l]
      exact ZFSet.mem_nameVal_iff.mpr
        ⟨ZFSet.checkName ∅ (j : Ordinal.{u}).toZFSet, p, hpG, hvmem,
          ZFSet.nameVal_checkName hGen.2.1 _⟩
    obtain ⟨k, hk, hkEq⟩ := mem_nat_toZFSet_iff.mp hjVal
    have hjk : j = k := Nat.cast_injective (Ordinal.toZFSet_injective hkEq)
    exact ⟨n, l, j, hjk ▸ hk, rfl⟩
  · rintro ⟨n, l, j, hjlt, rfl⟩
    have hjVal : (j : Ordinal.{u}).toZFSet ∈
        ZFSet.nameVal G (ZFSet.zfApp vDotAll (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
          (γ n).1) (l : Ordinal.{u}).toZFSet)) := by
      rw [hvVal n l]
      exact mem_nat_toZFSet_iff.mpr ⟨j, hjlt, rfl⟩
    obtain ⟨σ', p, hpG, hmemV, hσ'Val⟩ := ZFSet.mem_nameVal_iff.mp hjVal
    have hvSub := (mem_powersetIn_iff.mp (zfApp_mem_of_isFunc hvDotAllFunc
      (ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨nat_toZFSet_mem_omega0 n, (γ n).2⟩,
        nat_toZFSet_mem_omega0 l⟩))).1
    obtain ⟨hσ'Chk, _⟩ := ZFSet.pair_mem_prod.mp (hvSub hmemV)
    obtain ⟨j', rfl⟩ := (mem_checkNameOmegaSet_iff σ').mp hσ'Chk
    rw [ZFSet.nameVal_checkName hGen.2.1] at hσ'Val
    have hjEq : j' = j := Nat.cast_injective (Ordinal.toZFSet_injective hσ'Val)
    subst hjEq
    have hmemΓ := (hΓIff n l j' p).mpr ⟨hGen.1 p hpG, by rw [hgApp n]; exact hmemV⟩
    exact ⟨ZFSet.checkName ∅ (ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet
      (l : Ordinal.{u}).toZFSet) (j' : Ordinal.{u}).toZFSet), p, hpG, hmemΓ,
      ZFSet.nameVal_checkName hGen.2.1 _⟩

/-- Unique natural-number match in `M[G]` from `nameVal_build_gamma`: if `c₀Z ∈ ω` agrees with
the `(n, l)`-slice of `nameVal G Γ`, then `c₀Z = (c n (γ n) l : Ordinal.{u}).toZFSet`. -/
theorem nat_eq_of_gamma_match {M : ZFClass.{u}} {G : Set ZFSet.{u}}
    {c : ℕ → OmegaTwoIdx M → ℕ → ℕ} {γ : ℕ → OmegaTwoIdx M} {Γ : ZFSet.{u}}
    (hΓVal : ∀ z : ZFSet.{u}, z ∈ ZFSet.nameVal G Γ ↔
      ∃ (n l j : ℕ), j < c n (γ n) l ∧
        z = ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet (l : Ordinal.{u}).toZFSet)
          (j : Ordinal.{u}).toZFSet)
    {n l : ℕ} {c₀Z : ZFSet.{u}} (hc₀ω : c₀Z ∈ Ordinal.omega0.toZFSet)
    (hmatch : ∀ j ∈ Ordinal.omega0.toZFSet,
      j ∈ c₀Z ↔ ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet (l : Ordinal.{u}).toZFSet) j ∈
        ZFSet.nameVal G Γ) :
    c₀Z = (c n (γ n) l : Ordinal.{u}).toZFSet := by
  obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc₀ω
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hαω
  have hkEq : k = c n (γ n) l := by
    have hiff : ∀ j : ℕ, j < k ↔ j < c n (γ n) l := fun j ↦ by
      have h1 := hmatch (j : Ordinal.{u}).toZFSet (nat_toZFSet_mem_omega0 j)
      rw [hΓVal] at h1
      have hleft : (j : Ordinal.{u}).toZFSet ∈ (k : Ordinal.{u}).toZFSet ↔ j < k :=
        ⟨fun hj ↦ by
          obtain ⟨j', hj', hj'Eq⟩ := mem_nat_toZFSet_iff.mp hj
          exact (Nat.cast_injective (Ordinal.toZFSet_injective hj'Eq)).symm ▸ hj',
         fun hj ↦ mem_nat_toZFSet_iff.mpr ⟨j, hj, rfl⟩⟩
      have hright : (∃ n' l' j' : ℕ, j' < c n' (γ n') l' ∧
          ZFSet.pair (ZFSet.pair (n : Ordinal.{u}).toZFSet (l : Ordinal.{u}).toZFSet)
            (j : Ordinal.{u}).toZFSet =
          ZFSet.pair (ZFSet.pair (n' : Ordinal.{u}).toZFSet (l' : Ordinal.{u}).toZFSet)
            (j' : Ordinal.{u}).toZFSet) ↔ j < c n (γ n) l := by
        constructor
        · rintro ⟨n', l', j', hj', hEq⟩
          obtain ⟨e1, ej⟩ := ZFSet.pair_injective hEq
          obtain ⟨en, el⟩ := ZFSet.pair_injective e1
          have hn' : n = n' := Nat.cast_injective (Ordinal.toZFSet_injective en)
          have hl' : l = l' := Nat.cast_injective (Ordinal.toZFSet_injective el)
          have hj'' : j = j' := Nat.cast_injective (Ordinal.toZFSet_injective ej)
          subst hn' hl' hj''; exact hj'
        · intro hj; exact ⟨n, l, j, hj, rfl⟩
      exact hleft.symm.trans (h1.trans hright)
    rcases lt_trichotomy k (c n (γ n) l) with hlt | rfl | hgt
    · exact ((hiff k).mpr hlt).false.elim
    · rfl
    · exact ((hiff (c n (γ n) l)).mp hgt).false.elim
  rw [hkEq]

end SyntacticBridges

end Papers.arxiv_2412_11191

end
