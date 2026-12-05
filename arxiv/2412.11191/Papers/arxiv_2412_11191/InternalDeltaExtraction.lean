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

public import Papers.arxiv_2412_11191.InternalDeltaSystems

/-!
# Internal Transfinite Recursion, Fodor's Lemma, and $\mathsf{CH}$ Cardinality Helpers in `M`

This module provides the internal transfinite recursion and pressing-down infrastructure inside any
transitive $\mathrm{ZFC}$-model class `M : ZFClass.{u}` (`hM : M.IsZFCModel`) needed for the
relativized $\Delta$-system and extraction lemmas in Section 2.4 of Damian Głodkowski and Piotr
Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), under standard Lean axioms:

1. **Internal transfinite recursion (`exists_transfinite_rec_in_model`)**: recursion along any
   well-founded relation `(D, R)` inside `M`, plus ordinal specialization
   `exists_ord_rec_in_model` and minimal-ordinal selection `exists_least_ord_in_model`.
2. **Internal $\mathsf{CH}$ weak power & $\omega_2^M$-subtraction
   (`hasModelWeakPowerEq_omegaOne_of_ch`, `unbounded_sdiff_of_inj_omegaOne`)**.
3. **Internal clubs, stationary sets, and Fodor's pressing-down lemma on $\omega_2^M$
   (`IsModelClubOmegaTwo`, `IsModelStationaryOmegaTwo`, `fodor_omegaTwo_in_model`)**.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

universe u

section InternalDeltaExtraction

private lemma zfApp_eq_of_isPartialFunc {f x v : ZFSet.{u}}
    (hf : ZFSet.IsPartialFunc f) (hxv : ZFSet.pair x v ∈ f) :
    ZFSet.zfApp f x = v :=
  ZFSet.zfApp_eq_of_pair_mem ⟨fun z hz ↦ by
    obtain ⟨a, b, rfl⟩ := hf.1 z hz
    exact ⟨a, b, rfl⟩, hf.2⟩ hxv

/-- Internal transfinite recursion inside `M`: for any well-founded strict order `(D, R)` in `M`
and step function `G ∈ M` on partial approximations `D ⇀ Y`, there exists `F ∈ M` with
`ZFSet.IsFunc D Y F` satisfying `F(x) = G(F ↾ {y ∈ D | y <_R x})` for all `x ∈ D`. -/
theorem exists_transfinite_rec_in_model {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {D R Y G : ZFSet.{u}} (hDM : D ∈ M) (hRM : R ∈ M) (hYM : Y ∈ M) (hGM : G ∈ M)
    (hRwf : WellFounded (fun a b : ZFSet.{u} ↦ a ∈ D ∧ b ∈ D ∧ ZFSet.pair a b ∈ R))
    (hRtrans : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
      ZFSet.pair a b ∈ R → ZFSet.pair b c ∈ R → ZFSet.pair a c ∈ R)
    (hGFunc : ZFSet.IsFunc (M.powersetIn (D.prod Y)) Y G) :
    ∃ F ∈ M, ZFSet.IsFunc D Y F ∧ ∀ x ∈ D,
      ZFSet.zfApp F x =
        ZFSet.zfApp G (ZFSet.funcRestrict F (D.sep fun y ↦ ZFSet.pair y x ∈ R)) := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hRirrefl : ∀ a ∈ D, ZFSet.pair a a ∉ R := fun a ha ↦
    hRwf.induction a (C := fun u ↦ u ∈ D → ZFSet.pair u u ∉ R)
      (fun u ih hu huu ↦ ih u ⟨hu, hu, huu⟩ hu huu) ha
  let PBase := M.powersetIn (D.prod Y)
  have hPBaseM : PBase ∈ M := hZF.powersetIn_mem (hrud.prod_mem hDM hYM)
  let IsApprox : ZFSet.{u} → Prop := fun f ↦
    ZFSet.IsPartialFunc f ∧
    (∀ x y : ZFSet.{u}, y ∈ D → ZFSet.pair y x ∈ R → x ∈ f.dom → y ∈ f.dom) ∧
    (∀ x v : ZFSet.{u}, ZFSet.pair x v ∈ f →
      ZFSet.pair (f.sep fun z ↦ ∃ y w : ZFSet.{u},
        z = ZFSet.pair y w ∧ y ∈ D ∧ ZFSet.pair y x ∈ R) v ∈ G)
  let ApproxFam := PBase.sep IsApprox
  have hApproxM : ApproxFam ∈ M := by
    have hPred : M.StDef 1 (fun xs ↦
        ∀ x v : M, ZFSet.pair x.1 v.1 ∈ (xs 0).1 →
          ∃ g : M, (∀ z : M, z.1 ∈ g.1 ↔ z.1 ∈ (xs 0).1 ∧
            ∃ y w : M, z.1 = ZFSet.pair y.1 w.1 ∧ y.1 ∈ D ∧ ZFSet.pair y.1 x.1 ∈ R) ∧
          ZFSet.pair g.1 v.1 ∈ G) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.all <| StDef.all <|
          ((isDef_pairMem htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).imp <|
          StDef.ex <|
            (StDef.all ((StDef.of_mem 0 1).iff <|
              (StDef.of_mem 0 4).and <|
                StDef.ex <| StDef.ex <|
                  ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 7)).and <|
                  (StDef.of_mem_const 1 ⟨D, hDM⟩).and
                  (stDef_pairMem_const htr ⟨R, hRM⟩ 1 5))).and
            (stDef_pairMem_const htr ⟨G, hGM⟩ 0 1)
    have hDownDef : M.StDef 1 (fun xs ↦
        ∀ x y : M, y.1 ∈ D → ZFSet.pair y.1 x.1 ∈ R →
          (∃ w : M, ZFSet.pair x.1 w.1 ∈ (xs 0).1) →
          ∃ w : M, ZFSet.pair y.1 w.1 ∈ (xs 0).1) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.all <| StDef.all <|
          (StDef.of_mem_const 0 ⟨D, hDM⟩).imp <|
          (stDef_pairMem_const htr ⟨R, hRM⟩ 0 1).imp <|
          (StDef.ex ((isDef_pairMem htr).relabel (![2, 0, 3] : Fin 3 → Fin 4))).imp <|
          StDef.ex ((isDef_pairMem htr).relabel (![1, 0, 3] : Fin 3 → Fin 4))
    have hDef : M.StDef 1 (fun xs ↦ IsApprox (xs 0).1) :=
      StDef.congr (fun xs ↦ by
        simp only [IsApprox]
        refine and_congr_right fun _ ↦ and_congr ?_ ?_
        · constructor
          · intro h x y hyD hyx ⟨w, hxw⟩
            obtain ⟨wy, hwy⟩ := ZFSet.mem_dom_iff.mp
              (h x.1 y.1 hyD hyx (ZFSet.mem_dom_iff.mpr ⟨w.1, hxw⟩))
            exact ⟨⟨wy, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hwy)⟩, hwy⟩
          · intro h x y hyD hyx hxDom
            obtain ⟨w, hxw⟩ := ZFSet.mem_dom_iff.mp hxDom
            obtain ⟨wy, hwy⟩ := h ⟨x, pair_left_mem htr (htr.mem_of_mem (xs 0).2 hxw)⟩
              ⟨y, htr.mem_of_mem hDM hyD⟩ hyD hyx
              ⟨⟨w, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hxw)⟩, hxw⟩
            exact ZFSet.mem_dom_iff.mpr ⟨wy.1, hwy⟩
        · constructor
          · intro h x v hxv
            let g := (xs 0).1.sep fun z ↦ ∃ y w : ZFSet.{u},
              z = ZFSet.pair y w ∧ y ∈ D ∧ ZFSet.pair y x.1 ∈ R
            have hgM : g ∈ M := (StDef.congr (fun zs ↦ by
                simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val]
                exact ⟨fun ⟨y, w, hz, hyD, hyx⟩ ↦
                    ⟨⟨y, htr.mem_of_mem hDM hyD⟩,
                     ⟨w, pair_right_mem htr (hz ▸ (zs 0).2)⟩,
                     hz, hyD, hyx⟩,
                  fun ⟨y, w, hz, hyD, hyx⟩ ↦ ⟨y.1, w.1, hz, hyD, hyx⟩⟩) <|
              StDef.ex <| StDef.ex <|
                ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
                (StDef.of_mem_const 1 ⟨D, hDM⟩).and <|
                (((((isDef_pairMem htr).relabel (![2, 1, 0] : Fin 3 → Fin 3)).fix
                  ⟨R, hRM⟩).fix x).relabel (![1] : Fin 1 → Fin 3))).sep_mem htr hcomp (xs 0).2
            refine ⟨⟨g, hgM⟩, fun z ↦ ?_, h x.1 v.1 hxv⟩
            simp only [g, ZFSet.mem_sep]
            refine and_congr_right fun hzf ↦ ⟨fun ⟨y, w, hzEq, hyD, hyx⟩ ↦ ?_,
              fun ⟨y, w, hzEq, hyD, hyx⟩ ↦ ⟨y.1, w.1, hzEq, hyD, hyx⟩⟩
            exact ⟨⟨y, pair_left_mem htr (hzEq ▸ htr.mem_of_mem (xs 0).2 hzf)⟩,
              ⟨w, pair_right_mem htr (hzEq ▸ htr.mem_of_mem (xs 0).2 hzf)⟩, hzEq, hyD, hyx⟩
          · intro h x v hxv
            obtain ⟨g, hgIff, hgG⟩ := h ⟨x, pair_left_mem htr (htr.mem_of_mem (xs 0).2 hxv)⟩
              ⟨v, pair_right_mem htr (htr.mem_of_mem (xs 0).2 hxv)⟩ hxv
            have hgEq : g.1 = (xs 0).1.sep fun z ↦ ∃ y w : ZFSet.{u},
                z = ZFSet.pair y w ∧ y ∈ D ∧ ZFSet.pair y x ∈ R := by
              ext z
              rw [ZFSet.mem_sep]
              constructor
              · intro hzg
                obtain ⟨hzf, y, w, hzEq, hyD, hyx⟩ := (hgIff ⟨z, htr.mem_of_mem g.2 hzg⟩).mp hzg
                exact ⟨hzf, y.1, w.1, hzEq, hyD, hyx⟩
              · rintro ⟨hzf, y, w, hzEq, hyD, hyx⟩
                have hzM := htr.mem_of_mem (xs 0).2 hzf
                exact (hgIff ⟨z, hzM⟩).mpr ⟨hzf,
                  ⟨y, pair_left_mem htr (hzEq ▸ hzM)⟩,
                  ⟨w, pair_right_mem htr (hzEq ▸ hzM)⟩, hzEq, hyD, hyx⟩
            exact hgEq ▸ hgG) <|
      (isDef_isPartialFunc htr).and <| hDownDef.and hPred
    exact hDef.sep_mem htr hcomp hPBaseM
  have hAgree : ∀ f₁ ∈ ApproxFam, ∀ f₂ ∈ ApproxFam, ∀ x ∈ D,
      x ∈ f₁.dom → x ∈ f₂.dom → ZFSet.zfApp f₁ x = ZFSet.zfApp f₂ x := by
    intro f₁ hf₁ f₂ hf₂ x hxD
    induction x using hRwf.induction with
    | h x ih =>
      intro hx1 hx2
      obtain ⟨hf₁P, hPF1, hDown1, hStep1⟩ := ZFSet.mem_sep.mp hf₁
      obtain ⟨hf₂P, hPF2, hDown2, hStep2⟩ := ZFSet.mem_sep.mp hf₂
      obtain ⟨v₁, hv₁⟩ := ZFSet.mem_dom_iff.mp hx1
      obtain ⟨v₂, hv₂⟩ := ZFSet.mem_dom_iff.mp hx2
      have hApp1 : ZFSet.zfApp f₁ x = v₁ := zfApp_eq_of_isPartialFunc hPF1 hv₁
      have hApp2 : ZFSet.zfApp f₂ x = v₂ := zfApp_eq_of_isPartialFunc hPF2 hv₂
      rw [hApp1, hApp2]
      let g₁ := f₁.sep fun z ↦ ∃ y w : ZFSet.{u}, z = ZFSet.pair y w ∧ y ∈ D ∧ ZFSet.pair y x ∈ R
      let g₂ := f₂.sep fun z ↦ ∃ y w : ZFSet.{u}, z = ZFSet.pair y w ∧ y ∈ D ∧ ZFSet.pair y x ∈ R
      have hgEq : g₁ = g₂ := by
        ext z
        simp only [g₁, g₂, ZFSet.mem_sep]
        constructor
        · rintro ⟨hz1, y, w, rfl, hyD, hyx⟩
          have hyDom1 : y ∈ f₁.dom := ZFSet.mem_dom_iff.mpr ⟨w, hz1⟩
          have hyDom2 : y ∈ f₂.dom := hDown2 x y hyD hyx hx2
          obtain ⟨w₂, hw₂⟩ := ZFSet.mem_dom_iff.mp hyDom2
          have hwEq : w = w₂ := by
            have := ih y ⟨hyD, hxD, hyx⟩ hyD hyDom1 hyDom2
            rw [zfApp_eq_of_isPartialFunc hPF1 hz1, zfApp_eq_of_isPartialFunc hPF2 hw₂] at this
            exact this
          exact ⟨hwEq ▸ hw₂, y, w, rfl, hyD, hyx⟩
        · rintro ⟨hz2, y, w, rfl, hyD, hyx⟩
          have hyDom2 : y ∈ f₂.dom := ZFSet.mem_dom_iff.mpr ⟨w, hz2⟩
          have hyDom1 : y ∈ f₁.dom := hDown1 x y hyD hyx hx1
          obtain ⟨w₁, hw₁⟩ := ZFSet.mem_dom_iff.mp hyDom1
          have hwEq : w = w₁ := by
            have := ih y ⟨hyD, hxD, hyx⟩ hyD hyDom1 hyDom2
            rw [zfApp_eq_of_isPartialFunc hPF1 hw₁, zfApp_eq_of_isPartialFunc hPF2 hz2] at this
            exact this.symm
          exact ⟨hwEq ▸ hw₁, y, w, rfl, hyD, hyx⟩
      have hg1M : g₁ ∈ M :=
        (StDef.congr (fun zs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            exact ⟨fun ⟨y, w, hz, hyD, hyx⟩ ↦
                ⟨⟨y, htr.mem_of_mem hDM hyD⟩,
                 ⟨w, pair_right_mem htr (hz ▸ (zs 0).2)⟩,
                 hz, hyD, hyx⟩,
              fun ⟨y, w, hz, hyD, hyx⟩ ↦ ⟨y.1, w.1, hz, hyD, hyx⟩⟩) <|
          StDef.ex <| StDef.ex <|
            ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
            (StDef.of_mem_const 1 ⟨D, hDM⟩).and <|
            (((((isDef_pairMem htr).relabel (![2, 1, 0] : Fin 3 → Fin 3)).fix
              ⟨R, hRM⟩).fix ⟨x, htr.mem_of_mem hDM hxD⟩).relabel
              (![1] : Fin 1 → Fin 3))).sep_mem htr hcomp
          (mem_powersetIn_iff.mp hf₁P).2
      have hg1In : g₁ ∈ PBase :=
        mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset.trans (mem_powersetIn_iff.mp hf₁P).1, hg1M⟩
      obtain ⟨u, _, huU⟩ := hGFunc.2 g₁ hg1In
      exact (huU v₁ (hStep1 x v₁ hv₁)).trans (huU v₂ (hgEq ▸ hStep2 x v₂ hv₂)).symm
  have hEx : ∀ x ∈ D, ∃ f ∈ ApproxFam, x ∈ f.dom := by
    intro x hxD
    induction x using hRwf.induction with
    | h x ih =>
      have hxM : x ∈ M := htr.mem_of_mem hDM hxD
      let prev := (D.prod Y).sep fun z ↦
        ∃ y w : ZFSet.{u}, z = ZFSet.pair y w ∧ y ∈ D ∧ ZFSet.pair y x ∈ R ∧
          ∃ f ∈ ApproxFam, z ∈ f
      have hprevM : prev ∈ M :=
        (StDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            exact ⟨fun ⟨y, w, hz, hyD, hyx, f, hfA, hzf⟩ ↦
                ⟨⟨y, htr.mem_of_mem hDM hyD⟩,
                 ⟨w, pair_right_mem htr (hz ▸ (xs 0).2)⟩,
                 hz, hyD, hyx, ⟨f, htr.mem_of_mem hApproxM hfA⟩, hfA, hzf⟩,
              fun ⟨y, w, hz, hyD, hyx, f, hfA, hzf⟩ ↦ ⟨y.1, w.1, hz, hyD, hyx, f.1, hfA, hzf⟩⟩) <|
          StDef.ex <| StDef.ex <|
            ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
            (StDef.of_mem_const 1 ⟨D, hDM⟩).and <|
            (((((isDef_pairMem htr).relabel (![2, 1, 0] : Fin 3 → Fin 3)).fix
              ⟨R, hRM⟩).fix ⟨x, hxM⟩).relabel (![1] : Fin 1 → Fin 3)).and <|
            StDef.ex ((StDef.of_mem_const 0 ⟨ApproxFam, hApproxM⟩).and
              (StDef.of_mem 3 0))).sep_mem htr hcomp (hrud.prod_mem hDM hYM)
      have hprevPBase : prev ∈ PBase := mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hprevM⟩
      have hprevPF : ZFSet.IsPartialFunc prev := by
        refine ⟨fun z hz ↦ ZFSet.mem_prod.mp (ZFSet.sep_subset hz) |> fun ⟨a, _, b, _, e⟩ ↦
            ⟨a, b, e⟩, fun a b₁ b₂ h1 h2 ↦ ?_⟩
        obtain ⟨_, y₁, w₁, hp1, hy₁D, _, f₁, hf₁, hzf₁⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, y₂, w₂, hp2, _, _, f₂, hf₂, hzf₂⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨ey1, _⟩ := ZFSet.pair_injective hp1
        obtain ⟨ey2, _⟩ := ZFSet.pair_injective hp2
        have hEq := hAgree f₁ hf₁ f₂ hf₂ a (ey1 ▸ hy₁D)
          (ZFSet.mem_dom_iff.mpr ⟨b₁, hzf₁⟩) (ZFSet.mem_dom_iff.mpr ⟨b₂, hzf₂⟩)
        rw [zfApp_eq_of_isPartialFunc (ZFSet.mem_sep.mp hf₁).2.1 hzf₁,
          zfApp_eq_of_isPartialFunc (ZFSet.mem_sep.mp hf₂).2.1 hzf₂] at hEq
        exact hEq
      have hprevDom : ∀ y, y ∈ prev.dom ↔ y ∈ D ∧ ZFSet.pair y x ∈ R := by
        intro y
        rw [ZFSet.mem_dom_iff]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨_, y', _, hp, hy'D, hy'x, _⟩ := ZFSet.mem_sep.mp hw
          obtain ⟨rfl, _⟩ := ZFSet.pair_injective hp
          exact ⟨hy'D, hy'x⟩
        · rintro ⟨hyD, hyx⟩
          obtain ⟨f, hf, hyDom⟩ := ih y ⟨hyD, hxD, hyx⟩ hyD
          obtain ⟨w, hw⟩ := ZFSet.mem_dom_iff.mp hyDom
          have hwY := (ZFSet.pair_mem_prod.mp
            ((mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hf).1).1 hw)).2
          exact ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hyD, hwY⟩,
            y, w, rfl, hyD, hyx, f, hf, hw⟩⟩
      let v := ZFSet.zfApp G prev
      obtain ⟨v', hv'G, _⟩ := hGFunc.2 prev hprevPBase
      have hvG : ZFSet.pair prev v ∈ G := by
        have hvEq : v = v' := zfApp_eq_of_isPartialFunc hGFunc.isPartialFunc hv'G
        exact hvEq ▸ hv'G
      have hvY : v ∈ Y := (ZFSet.pair_mem_prod.mp (hGFunc.1 hvG)).2
      let fx := prev ∪ {ZFSet.pair x v}
      have hfxM : fx ∈ M := hrud.union_mem hprevM
        (hrud.singleton_mem (hrud.pair_mem hxM (htr.mem_of_mem hYM hvY)))
      have hxNotPrev : x ∉ prev.dom := fun h ↦ hRirrefl x hxD ((hprevDom x).mp h).2
      have hfxApprox : fx ∈ ApproxFam := by
        refine ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr ⟨fun z hz ↦ ?_, hfxM⟩, ?_, ?_, ?_⟩
        · rcases ZFSet.mem_union.mp hz with hzp | hzs
          · exact ZFSet.sep_subset hzp
          · rw [ZFSet.mem_singleton.mp hzs]
            exact ZFSet.pair_mem_prod.mpr ⟨hxD, hvY⟩
        · refine ⟨fun z hz ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
          · rcases ZFSet.mem_union.mp hz with hzp | hzs
            · exact hprevPF.1 z hzp
            · exact ⟨x, v, ZFSet.mem_singleton.mp hzs⟩
          · rcases ZFSet.mem_union.mp h1 with h1p | h1s <;>
            rcases ZFSet.mem_union.mp h2 with h2p | h2s
            · exact hprevPF.2 a b₁ b₂ h1p h2p
            · obtain ⟨rfl, _⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h2s)
              exact (hxNotPrev (ZFSet.mem_dom_iff.mpr ⟨b₁, h1p⟩)).elim
            · obtain ⟨rfl, _⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h1s)
              exact (hxNotPrev (ZFSet.mem_dom_iff.mpr ⟨b₂, h2p⟩)).elim
            · obtain ⟨_, eb1⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h1s)
              obtain ⟨_, eb2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h2s)
              exact eb1.trans eb2.symm
        · intro a y hyD hya haDom
          have haCase : a = x ∨ a ∈ prev.dom := by
            obtain ⟨w, hw⟩ := ZFSet.mem_dom_iff.mp haDom
            rcases ZFSet.mem_union.mp hw with hwp | hws
            · exact .inr (ZFSet.mem_dom_iff.mpr ⟨w, hwp⟩)
            · exact .inl (ZFSet.pair_injective (ZFSet.mem_singleton.mp hws)).1
          have hyPrev : y ∈ prev.dom := by
            rcases haCase with rfl | hap
            · exact (hprevDom y).mpr ⟨hyD, hya⟩
            · obtain ⟨haD', hax⟩ := (hprevDom a).mp hap
              exact (hprevDom y).mpr ⟨hyD, hRtrans y hyD a haD' x hxD hya hax⟩
          obtain ⟨wy, hwy⟩ := ZFSet.mem_dom_iff.mp hyPrev
          exact ZFSet.mem_dom_iff.mpr ⟨wy, ZFSet.mem_union.mpr (.inl hwy)⟩
        · intro a w haw
          rcases ZFSet.mem_union.mp haw with hap | has
          · obtain ⟨_, y', w', hpEq, hy'D, hy'x, f, hf, hwf⟩ := ZFSet.mem_sep.mp hap
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
            have hgEq : (fx.sep fun z ↦ ∃ y u : ZFSet.{u},
                z = ZFSet.pair y u ∧ y ∈ D ∧ ZFSet.pair y a ∈ R) =
              (f.sep fun z ↦ ∃ y u : ZFSet.{u},
                z = ZFSet.pair y u ∧ y ∈ D ∧ ZFSet.pair y a ∈ R) := by
              ext z
              simp only [fx, ZFSet.mem_sep, ZFSet.mem_union, ZFSet.mem_singleton]
              constructor
              · rintro ⟨hzfx, y, u, rfl, hyD, hya⟩
                have hyx : ZFSet.pair y x ∈ R := hRtrans y hyD a hy'D x hxD hya hy'x
                have hyf : y ∈ f.dom :=
                  (ZFSet.mem_sep.mp hf).2.2.1 a y hyD hya (ZFSet.mem_dom_iff.mpr ⟨w, hwf⟩)
                obtain ⟨uf, huf⟩ := ZFSet.mem_dom_iff.mp hyf
                have huEq : u = uf := by
                  rcases hzfx with hzp | hzs
                  · exact hprevPF.2 y u uf hzp
                      (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hyD,
                        (ZFSet.pair_mem_prod.mp ((mem_powersetIn_iff.mp
                          (ZFSet.mem_sep.mp hf).1).1 huf)).2⟩,
                        y, uf, rfl, hyD, hyx, f, hf, huf⟩)
                  · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hzs
                    exact (hRirrefl y hyD hyx).elim
                exact ⟨huEq ▸ huf, y, u, rfl, hyD, hya⟩
              · rintro ⟨hzf, y, u, rfl, hyD, hya⟩
                have hyx : ZFSet.pair y x ∈ R := hRtrans y hyD a hy'D x hxD hya hy'x
                have huY := (ZFSet.pair_mem_prod.mp
                  ((mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hf).1).1 hzf)).2
                exact ⟨.inl (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hyD, huY⟩,
                  y, u, rfl, hyD, hyx, f, hf, hzf⟩), y, u, rfl, hyD, hya⟩
            rw [hgEq]
            exact (ZFSet.mem_sep.mp hf).2.2.2 a w hwf
          · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp has)
            have hgEq : (fx.sep fun z ↦ ∃ y u : ZFSet.{u},
                z = ZFSet.pair y u ∧ y ∈ D ∧ ZFSet.pair y a ∈ R) = prev := by
              ext z
              simp only [fx, ZFSet.mem_sep, ZFSet.mem_union, ZFSet.mem_singleton]
              constructor
              · rintro ⟨hzfx, y, u, rfl, hyD, hyx⟩
                rcases hzfx with hzp | hzs
                · exact hzp
                · obtain ⟨rfl, _⟩ := ZFSet.pair_injective hzs
                  exact (hRirrefl y hyD hyx).elim
              · intro hzp
                obtain ⟨_, y, u, hpEq, hyD, hyx, _⟩ := ZFSet.mem_sep.mp hzp
                subst hpEq
                exact ⟨.inl hzp, y, u, rfl, hyD, hyx⟩
            rw [hgEq]
            exact hvG
      exact ⟨fx, hfxApprox, ZFSet.mem_dom_iff.mpr ⟨v, ZFSet.mem_union.mpr
        (.inr (ZFSet.mem_singleton.mpr rfl))⟩⟩
  let F := (D.prod Y).sep fun z ↦ ∃ f ∈ ApproxFam, z ∈ f
  have hFM : F ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨fun ⟨f, hfA, hzf⟩ ↦ ⟨⟨f, htr.mem_of_mem hApproxM hfA⟩, hfA, hzf⟩,
          fun ⟨f, hfA, hzf⟩ ↦ ⟨f.1, hfA, hzf⟩⟩) <|
      StDef.ex ((StDef.of_mem_const 0 ⟨ApproxFam, hApproxM⟩).and (StDef.of_mem 1 0))).sep_mem
      htr hcomp (hrud.prod_mem hDM hYM)
  have hFFunc : ZFSet.IsFunc D Y F := by
    refine ⟨ZFSet.sep_subset, fun x hxD ↦ ?_⟩
    obtain ⟨f, hf, hxDom⟩ := hEx x hxD
    obtain ⟨v, hv⟩ := ZFSet.mem_dom_iff.mp hxDom
    have hvY := (ZFSet.pair_mem_prod.mp
      ((mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hf).1).1 hv)).2
    refine ⟨v, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hxD, hvY⟩, f, hf, hv⟩, fun w hw ↦ ?_⟩
    obtain ⟨_, f', hf', hwf'⟩ := ZFSet.mem_sep.mp hw
    have hEq := hAgree f hf f' hf' x hxD hxDom (ZFSet.mem_dom_iff.mpr ⟨w, hwf'⟩)
    rw [zfApp_eq_of_isPartialFunc (ZFSet.mem_sep.mp hf).2.1 hv,
      zfApp_eq_of_isPartialFunc (ZFSet.mem_sep.mp hf').2.1 hwf'] at hEq
    exact hEq.symm
  refine ⟨F, hFM, hFFunc, fun x hxD ↦ ?_⟩
  obtain ⟨f, hf, hxDom⟩ := hEx x hxD
  obtain ⟨v, hv⟩ := ZFSet.mem_dom_iff.mp hxDom
  have hvF : ZFSet.pair x v ∈ F := ZFSet.mem_sep.mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨hxD,
      (ZFSet.pair_mem_prod.mp ((mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hf).1).1 hv)).2⟩,
     f, hf, hv⟩
  have hAppFx : ZFSet.zfApp F x = v := zfApp_eq_of_isPartialFunc hFFunc.isPartialFunc hvF
  have hRestrEq : ZFSet.funcRestrict F (D.sep fun y ↦ ZFSet.pair y x ∈ R) =
      f.sep fun z ↦ ∃ y w : ZFSet.{u}, z = ZFSet.pair y w ∧ y ∈ D ∧ ZFSet.pair y x ∈ R := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · intro hz
      obtain ⟨hzF, a, haS, b, rfl⟩ := ZFSet.mem_sep.mp hz
      obtain ⟨haD, hax⟩ := ZFSet.mem_sep.mp haS
      have haDom : a ∈ f.dom := (ZFSet.mem_sep.mp hf).2.2.1 x a haD hax hxDom
      obtain ⟨bf, hbf⟩ := ZFSet.mem_dom_iff.mp haDom
      have hbfF : ZFSet.pair a bf ∈ F := ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨haD,
          (ZFSet.pair_mem_prod.mp ((mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hf).1).1 hbf)).2⟩,
         f, hf, hbf⟩
      have hbEq : b = bf := (hFFunc.2 a haD).unique hzF hbfF
      exact ⟨hbEq ▸ hbf, a, b, rfl, haD, hax⟩
    · rintro ⟨hzf, a, b, rfl, haD, hax⟩
      have hbY := (ZFSet.pair_mem_prod.mp
        ((mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hf).1).1 hzf)).2
      exact ZFSet.pair_mem_funcRestrict_iff.mpr
        ⟨ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨haD, hbY⟩, f, hf, hzf⟩,
         ZFSet.mem_sep.mpr ⟨haD, hax⟩⟩
  rw [hAppFx, hRestrEq]
  exact (zfApp_eq_of_isPartialFunc hGFunc.isPartialFunc
    ((ZFSet.mem_sep.mp hf).2.2.2 x v hv)).symm

private noncomputable def epsSet (X : ZFSet.{u}) : ZFSet.{u} :=
  (X.prod X).sep fun p ↦ ∃ a b : ZFSet.{u}, p = ZFSet.pair a b ∧ a ∈ b

private lemma epsSet_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) {X : ZFSet.{u}} (hXM : X ∈ M) :
    epsSet X ∈ M :=
  let htr := hZF.isTransitiveClass
  (StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, hp, hab⟩ ↦
        ⟨⟨a, pair_left_mem htr (hp ▸ (xs 0).2)⟩,
         ⟨b, pair_right_mem htr (hp ▸ (xs 0).2)⟩, hp, hab⟩,
      fun ⟨a, b, hp, hab⟩ ↦ ⟨a.1, b.1, hp, hab⟩⟩) <|
    StDef.ex <| StDef.ex <|
      ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and
      (StDef.of_mem 1 0)).sep_mem htr hZF.satisfiesComprehension
    (hZF.isRudimentaryClosed.prod_mem hXM hXM)

private lemma mem_epsSet_iff {X a b : ZFSet.{u}} (ha : a ∈ X) (hb : b ∈ X) :
    ZFSet.pair a b ∈ epsSet X ↔ a ∈ b := by
  simp only [epsSet, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  refine ⟨fun ⟨_, a', b', hp, hab⟩ ↦ ?_, fun hab ↦ ⟨⟨ha, hb⟩, a, b, rfl, hab⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
  exact hab

private lemma wf_epsSet (X : ZFSet.{u}) :
    WellFounded (fun a b : ZFSet.{u} ↦ a ∈ X ∧ b ∈ X ∧ ZFSet.pair a b ∈ epsSet X) :=
  Subrelation.wf (fun ⟨ha, hb, h⟩ ↦ (mem_epsSet_iff ha hb).mp h) ZFSet.mem_wf

private lemma trans_epsSet {θ : Ordinal.{u}} :
    ∀ a ∈ θ.toZFSet, ∀ b ∈ θ.toZFSet, ∀ c ∈ θ.toZFSet,
      ZFSet.pair a b ∈ epsSet θ.toZFSet → ZFSet.pair b c ∈ epsSet θ.toZFSet →
      ZFSet.pair a c ∈ epsSet θ.toZFSet := fun a ha b hb c hc hab hbc ↦ by
  rw [mem_epsSet_iff ha hc]
  rw [mem_epsSet_iff ha hb] at hab
  rw [mem_epsSet_iff hb hc] at hbc
  obtain ⟨α, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hc
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Ordinal.toZFSet_mem_toZFSet_iff.mp hab).trans (Ordinal.toZFSet_mem_toZFSet_iff.mp hbc))

/-- Minimal-ordinal selection inside `M`: given a definable relation `P(a, β)` (`M.StDef 2`)
such that every `a ∈ A` has some `β ∈ θ.toZFSet` with `P(a, β)`, the function
`f(a) = min {β < θ | P(a, β)}` belongs to `M`. -/
theorem exists_least_ord_in_model {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {θ : Ordinal.{u}} {A : ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    (hθM : θ.toZFSet ∈ M) (hAM : A ∈ M) (hP : M.StDef 2 (fun xs ↦ P (xs 0).1 (xs 1).1))
    (hTot : ∀ a ∈ A, ∃ β ∈ θ.toZFSet, P a β) :
    ∃ f ∈ M, ZFSet.IsFunc A θ.toZFSet f ∧
      ∀ a ∈ A, P a (ZFSet.zfApp f a) ∧ ∀ γ ∈ ZFSet.zfApp f a, ¬ P a γ := by
  let htr := hZF.isTransitiveClass
  let f := (A.prod θ.toZFSet).sep fun q ↦ ∃ a β : M,
    a.1 ∈ A ∧ β.1 ∈ θ.toZFSet ∧ q = ZFSet.pair a.1 β.1 ∧ P a.1 β.1 ∧
    ∀ γ : M, γ.1 ∈ β.1 → ¬ P a.1 γ.1
  have hfM : f ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex <| StDef.ex <|
        (StDef.of_mem_const 1 ⟨A, hAM⟩).and <|
        (StDef.of_mem_const 0 ⟨θ.toZFSet, hθM⟩).and <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        (hP.relabel (![1, 0] : Fin 2 → Fin 3)).and <|
        StDef.all ((StDef.of_mem 0 1).imp ((hP.relabel (![2, 0] : Fin 2 → Fin 4)).not))).sep_mem
      htr hZF.satisfiesComprehension (hZF.isRudimentaryClosed.prod_mem hAM hθM)
  have hfFunc : ZFSet.IsFunc A θ.toZFSet f := by
    refine ⟨ZFSet.sep_subset, fun a haA ↦ ?_⟩
    let Sa : Set Ordinal.{u} := {ζ : Ordinal.{u} | ζ < θ ∧ P a ζ.toZFSet}
    have hSaNe : Sa.Nonempty := by
      obtain ⟨β, hβθ, hPaβ⟩ := hTot a haA
      obtain ⟨ζ, hζLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβθ
      exact ⟨ζ, hζLt, hPaβ⟩
    let ζ₀ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) Sa hSaNe
    obtain ⟨hζ₀Lt, hPaζ₀⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) Sa hSaNe
    have hζ₀θ := Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ₀Lt
    refine ⟨ζ₀.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨haA, hζ₀θ⟩,
        ⟨a, htr.mem_of_mem hAM haA⟩, ⟨ζ₀.toZFSet, htr.mem_of_mem hθM hζ₀θ⟩,
        haA, hζ₀θ, rfl, hPaζ₀, fun γ hγ ↦ ?_⟩, fun β' hβ' ↦ ?_⟩
    · obtain ⟨ξ, _, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      have hξLt : ξ < ζ₀ := Ordinal.toZFSet_mem_toZFSet_iff.mp (hγEq ▸ hγ)
      exact fun hPaξ ↦ WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) Sa
        ⟨hξLt.trans hζ₀Lt, hγEq ▸ hPaξ⟩ hξLt
    · obtain ⟨_, a', β'', _, hβ''θ, hpEq, hPaβ'', hMin'⟩ := ZFSet.mem_sep.mp hβ'
      obtain ⟨ea, eβ⟩ := ZFSet.pair_injective hpEq
      obtain ⟨ξ, _, hβ''Eq⟩ := Ordinal.mem_toZFSet_iff.mp hβ''θ
      rcases lt_trichotomy ξ ζ₀ with hlt | rfl | hgt
      · exact (WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) Sa
          ⟨hlt.trans hζ₀Lt, hβ''Eq ▸ ea ▸ hPaβ''⟩ hlt).elim
      · exact eβ.trans hβ''Eq.symm
      · exact (hMin' ⟨ζ₀.toZFSet, htr.mem_of_mem hθM hζ₀θ⟩
          (hβ''Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (ea ▸ hPaζ₀)).elim
  refine ⟨f, hfM, hfFunc, fun a haA ↦ ?_⟩
  have hmem := isFunc_pair_zfApp_mem hfFunc haA
  obtain ⟨_, a', β', _, _, hpEq, hPaβ, hMin⟩ := ZFSet.mem_sep.mp hmem
  obtain ⟨ea, eβ⟩ := ZFSet.pair_injective hpEq
  refine ⟨eβ ▸ ea ▸ hPaβ, fun γ hγ ↦ ?_⟩
  have hγM : γ ∈ M := htr.mem_of_mem (pair_right_mem htr (htr.mem_of_mem hfM hmem)) (eβ ▸ hγ)
  exact fun hPaγ ↦ hMin ⟨γ, hγM⟩ (eβ ▸ hγ) (ea.symm ▸ hPaγ)

/-- Transfinite recursion along an ordinal `θ.toZFSet ∈ M`: constructs `F ∈ M` with
`ZFSet.IsFunc θ.toZFSet Y F` and `F(α) = G(F ↾ α)` for all `α ∈ θ.toZFSet`. -/
theorem exists_ord_rec_in_model {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {θ : Ordinal.{u}} {Y G : ZFSet.{u}}
    (hθM : θ.toZFSet ∈ M) (hYM : Y ∈ M) (hGM : G ∈ M)
    (hGFunc : ZFSet.IsFunc (M.powersetIn (θ.toZFSet.prod Y)) Y G) :
    ∃ F ∈ M, ZFSet.IsFunc θ.toZFSet Y F ∧
      ∀ α ∈ θ.toZFSet, ZFSet.zfApp F α = ZFSet.zfApp G (ZFSet.funcRestrict F α) := by
  obtain ⟨F, hFM, hFFunc, hFRec⟩ := exists_transfinite_rec_in_model hZF hθM
    (epsSet_mem hZF hθM) hYM hGM (wf_epsSet θ.toZFSet) trans_epsSet hGFunc
  refine ⟨F, hFM, hFFunc, fun α hα ↦ ?_⟩
  have hSepEq : θ.toZFSet.sep (fun β ↦ ZFSet.pair β α ∈ epsSet θ.toZFSet) = α := by
    ext β
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨hβ, hβα⟩ ↦ (mem_epsSet_iff hβ hα).mp hβα, fun hβα ↦
      ⟨(ZFSet.isOrdinal_toZFSet θ).isTransitive.mem_trans hβα hα,
       (mem_epsSet_iff ((ZFSet.isOrdinal_toZFSet θ).isTransitive.mem_trans hβα hα) hα).mpr hβα⟩⟩
  rw [hFRec α hα, hSepEq]

/-- Under `M.HasModelContinuumEq M.modelOmegaOne`, `M` satisfies `HasModelWeakPowerEq` at
`M.modelOmegaOne`. -/
theorem hasModelWeakPowerEq_omegaOne_of_ch {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (hCH : M.HasModelContinuumEq M.modelOmegaOne) :
    M.HasModelWeakPowerEq M.modelOmegaOne := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  obtain ⟨_, Pω, hPωM, hPωIff, _, _, bCH, hbCHM, hbCH⟩ := hCH
  refine hasModelWeakPowerEq_iff.mpr ⟨hω1Card, fun μ hμLt hμCard ↦ ?_⟩
  have hμLeω : μ ≤ Ordinal.omega0 := by
    by_contra hgt
    push Not at hgt
    exact hμLt.not_ge (hωSpec.2.2 μ hgt hμCard)
  have hμM : μ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hμLt.le hω1M
  have hμSubω : μ.toZFSet ⊆ Ordinal.omega0.toZFSet := fun u hu ↦ by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hα.trans_le hμLeω)
  let Pμ := M.powersetIn μ.toZFSet
  have hPμM : Pμ ∈ M := hZF.powersetIn_mem hμM
  have hPμSubPω : Pμ ⊆ Pω := fun A hA ↦
    let ⟨hSub, hAM⟩ := mem_powersetIn_iff.mp hA
    (hPωIff A).mpr ⟨hAM, hSub.trans hμSubω⟩
  let g := ZFSet.funcRestrict bCH Pμ
  have hgM : g ∈ M := hZF.funcRestrict_mem hbCHM hPμM
  have hgInj : ZFSet.IsZFInjection Pμ M.modelOmegaOne.toZFSet g :=
    hbCH.isZFInjection.restrict hPμSubPω
  exact ⟨Pμ, hPμM, fun z ↦ mem_powersetIn_iff.trans and_comm, g, hgM, hgInj⟩

/-- Subtracting any set `B ∈ M` that injects into `M.modelOmegaOne.toZFSet` from an unbounded
subset `W ⊆ M.modelOmegaTwo.toZFSet` in `M` leaves an unbounded subset of
`M.modelOmegaTwo.toZFSet`. -/
theorem unbounded_sdiff_of_inj_omegaOne {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {W B : ZFSet.{u}} (hWM : W ∈ M) (hBM : B ∈ M) (hWSub : W ⊆ M.modelOmegaTwo.toZFSet)
    (hWUnb : ∀ β ∈ M.modelOmegaTwo.toZFSet, ∃ α ∈ W, β ∈ α)
    (hBInj : ∃ ι ∈ M, ZFSet.IsZFInjection B M.modelOmegaOne.toZFSet ι) :
    ∀ β ∈ M.modelOmegaTwo.toZFSet, ∃ α ∈ W \ B, β ∈ α := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  have hω2Reg : M.IsInnerModelRegularCardinal M.modelOmegaTwo :=
    hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
  intro β hβ
  by_contra hno
  push Not at hno
  obtain ⟨γ, hγLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
  have hSub : W \ B ⊆ (γ + 1).toZFSet := by
    intro α hαWB
    obtain ⟨δ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hWSub (ZFSet.mem_sdiff.mp hαWB).1)
    rcases lt_or_ge γ δ with hlt | hle
    · exact (hno _ hαWB (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)).elim
    · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr hle)
  have hγ1Lt : γ + 1 < M.modelOmegaTwo := by
    have hωM := hZF.stOmg0_toZFSet_mem
    have hγM : γ.toZFSet ∈ M := htr.mem_of_mem hω2M (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt)
    let constγ := Ordinal.omega0.toZFSet.prod {γ.toZFSet}
    have hconstM : constγ ∈ M := hrud.prod_mem hωM (hrud.singleton_mem hγM)
    have hconstFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet constγ := by
      refine ⟨fun z hz ↦ ?_, fun n hn ↦ ⟨γ.toZFSet,
        ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mpr rfl⟩, fun w hw ↦
          ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hw).2⟩⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
      rw [ZFSet.mem_singleton.mp hb]
      exact ZFSet.pair_mem_prod.mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγLt⟩
    obtain ⟨δ, hδLt, hδBnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg
      (hωSpec.1.trans hω2Spec.1) hconstM hconstFunc
    have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    have hγInδ := hδBnd ∅ h0ω γ.toZFSet
      (ZFSet.pair_mem_prod.mpr ⟨h0ω, ZFSet.mem_singleton.mpr rfl⟩)
    exact (Order.add_one_le_of_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp hγInδ)).trans_lt hδLt
  obtain ⟨ι₁, hι₁M, hι₁⟩ := hZF.stExst_isZFInjection_of_lt_innerModelOrdSucc hω1M hγ1Lt
  obtain ⟨ι₂, hι₂M, hι₂⟩ := hBInj
  have hγ1M : (γ + 1).toZFSet ∈ M := hZF.stToZFSet_mm_ofle hγ1Lt.le hω2M
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self hωSpec.1.le hω1Card
  let U := (γ + 1).toZFSet ∪ B
  have hUM : U ∈ M := hrud.union_mem hγ1M hBM
  have hWSubU : W ⊆ U := fun α hαW ↦ by
    by_cases hαB : α ∈ B
    · exact ZFSet.mem_union.mpr (.inr hαB)
    · exact ZFSet.mem_union.mpr (.inl (hSub (ZFSet.mem_sdiff.mpr ⟨hαW, hαB⟩)))
  let raw := (U.prod (M.modelOmegaOne.toZFSet.prod M.modelOmegaOne.toZFSet)).sep fun q ↦
    ∃ x a b : M, q = ZFSet.pair x.1 (ZFSet.pair a.1 b.1) ∧
      ((x.1 ∈ (γ + 1).toZFSet ∧ ZFSet.pair x.1 a.1 ∈ ι₁ ∧ b.1 = ∅) ∨
       (x.1 ∉ (γ + 1).toZFSet ∧ ZFSet.pair x.1 a.1 ∈ ι₂ ∧ b.1 = {∅}))
  have hrawM : raw ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]
        constructor
        · rintro ⟨x, a, b, hq, hdisj⟩
          exact ⟨x, a, b, ⟨ZFSet.pair a.1 b.1, hrud.pair_mem a.2 b.2⟩, hq, rfl, hdisj⟩
        · rintro ⟨x, a, b, w, hq, hw, hdisj⟩
          rw [hw] at hq
          exact ⟨x, a, b, hq, hdisj⟩) <|
      StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![3, 0, 4] : Fin 3 → Fin 5)).and <|
        ((isDef_isPair htr).relabel (![2, 1, 0] : Fin 3 → Fin 5)).and <|
        (((StDef.of_mem_const 3 ⟨_, hγ1M⟩).and <|
          (stDef_pairMem_const htr ⟨ι₁, hι₁M⟩ 3 2).and
          (StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩)).or
          (((StDef.of_mem_const 3 ⟨_, hγ1M⟩).not).and <|
            (stDef_pairMem_const htr ⟨ι₂, hι₂M⟩ 3 2).and
            (StDef.of_const_eq 1 ⟨{∅}, hrud.singleton_mem hrud.empty_mem⟩)))).sep_mem
      htr hZF.satisfiesComprehension (hrud.prod_mem hUM (hrud.prod_mem hω1M hω1M))
  have h01 : (∅ : ZFSet.{u}) ≠ {∅} := fun h ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm; exact ZFSet.notMem_empty ∅ hm
  have h0ω1 : (∅ : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hωSpec.1)
  have h1ω1 : ({∅} : ZFSet.{u}) ∈ M.modelOmegaOne.toZFSet := by
    have hEq : ({∅} : ZFSet.{u}) = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
        Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
      rfl
    exact hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((Ordinal.natCast_lt_omega0 1).trans hωSpec.1)
  have hrawInj :
      ZFSet.IsZFInjection U (M.modelOmegaOne.toZFSet.prod M.modelOmegaOne.toZFSet) raw := by
    refine ⟨⟨ZFSet.sep_subset, fun x hx ↦ ?_⟩, fun x₁ _ x₂ _ w h1 h2 ↦ ?_⟩
    · by_cases hx1 : x ∈ (γ + 1).toZFSet
      · obtain ⟨a, hxa, haU⟩ := hι₁.1.2 x hx1
        have haω1 := (ZFSet.pair_mem_prod.mp (hι₁.1.1 hxa)).2
        refine ⟨ZFSet.pair a ∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
            ⟨hx, ZFSet.pair_mem_prod.mpr ⟨haω1, h0ω1⟩⟩,
          ⟨x, htr.mem_of_mem hUM hx⟩, ⟨a, htr.mem_of_mem hω1M haω1⟩,
          ⟨∅, hrud.empty_mem⟩, rfl, .inl ⟨hx1, hxa, rfl⟩⟩, fun w hw ↦ ?_⟩
        obtain ⟨_, _, a', b', hp, hdisj⟩ := ZFSet.mem_sep.mp hw
        obtain ⟨ex, ew⟩ := ZFSet.pair_injective hp
        rcases hdisj with ⟨_, hxa', hb'⟩ | ⟨hno, _, _⟩
        · rw [ew, haU a'.1 (ex ▸ hxa'), hb']
        · exact (hno (ex ▸ hx1)).elim
      · have hxB : x ∈ B := (ZFSet.mem_union.mp hx).resolve_left hx1
        obtain ⟨a, hxa, haU⟩ := hι₂.1.2 x hxB
        have haω1 := (ZFSet.pair_mem_prod.mp (hι₂.1.1 hxa)).2
        refine ⟨ZFSet.pair a {∅}, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
            ⟨hx, ZFSet.pair_mem_prod.mpr ⟨haω1, h1ω1⟩⟩,
          ⟨x, htr.mem_of_mem hUM hx⟩, ⟨a, htr.mem_of_mem hω1M haω1⟩,
          ⟨{∅}, hrud.singleton_mem hrud.empty_mem⟩, rfl, .inr ⟨hx1, hxa, rfl⟩⟩, fun w hw ↦ ?_⟩
        obtain ⟨_, _, a', b', hp, hdisj⟩ := ZFSet.mem_sep.mp hw
        obtain ⟨ex, ew⟩ := ZFSet.pair_injective hp
        rcases hdisj with ⟨hx1', _, _⟩ | ⟨_, hxa', hb'⟩
        · exact (hx1 (ex ▸ hx1')).elim
        · rw [ew, haU a'.1 (ex ▸ hxa'), hb']
    · obtain ⟨_, x₁', a₁, b₁, hp1, hdisj1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, x₂', a₂, b₂, hp2, hdisj2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨ex1, ew1⟩ := ZFSet.pair_injective hp1
      obtain ⟨ex2, ew2⟩ := ZFSet.pair_injective hp2
      obtain ⟨ea, eb⟩ := ZFSet.pair_injective (ew1.symm.trans ew2)
      rw [ex1, ex2]
      rcases hdisj1 with ⟨hx1, hxa1, hb1⟩ | ⟨hx1, hxa1, hb1⟩ <;>
      rcases hdisj2 with ⟨hx2, hxa2, hb2⟩ | ⟨hx2, hxa2, hb2⟩
      · exact hι₁.2 x₁'.1 hx1 x₂'.1 hx2 a₁.1 hxa1 (ea ▸ hxa2)
      · exact (h01 (hb1.symm.trans (eb.trans hb2))).elim
      · exact (h01 (hb2.symm.trans (eb.symm.trans hb1))).elim
      · exact hι₂.2 x₁'.1 ((ZFSet.mem_union.mp (ex1 ▸ (ZFSet.pair_mem_prod.mp
            (ZFSet.sep_subset h1)).1)).resolve_left hx1)
          x₂'.1 ((ZFSet.mem_union.mp (ex2 ▸ (ZFSet.pair_mem_prod.mp
            (ZFSet.sep_subset h2)).1)).resolve_left hx2) a₁.1 hxa1 (ea ▸ hxa2)
  let eU := ZFSet.funcComp U M.modelOmegaOne.toZFSet raw π
  have heUM : eU ∈ M := hZF.funcComp_mem hUM (hrud.prod_mem hω1M hω1M) hω1M hrawM hπM hrawInj.1.1
  have heUInj : ZFSet.IsZFInjection U M.modelOmegaOne.toZFSet eU :=
    ZFSet.isZFInjection_funcComp hrawInj hπ
  obtain ⟨_, _, fW, hfWM, hfWBij⟩ := hasModelEquinumerous_omegaTwo_of_unbounded hM hWM hWSub hWUnb
  have hCardLe : M.modelOmegaTwo ≤ M.modelOmegaOne := by
    calc M.modelOmegaTwo = M.modelCard M.modelOmegaTwo.toZFSet :=
          (hM.modelCard_toZFSet_of_isInnerModelCardinal hω2Card).symm
      _ ≤ M.modelCard W :=
          (hM.modelCard_le_iff_exists_injection hω2M hWM).mpr
            ⟨ZFSet.funcInv M.modelOmegaTwo.toZFSet W fW, hZF.funcInv_mem hWM hω2M hfWM,
              (ZFSet.isZFBijection_funcInv hfWBij).isZFInjection⟩
      _ ≤ M.modelCard U := hM.modelCard_le_of_subset hWM hUM hWSubU
      _ ≤ M.modelCard M.modelOmegaOne.toZFSet :=
          (hM.modelCard_le_iff_exists_injection hUM hω1M).mpr ⟨eU, heUM, heUInj⟩
      _ = M.modelOmegaOne := hM.modelCard_toZFSet_of_isInnerModelCardinal hω1Card
  exact hω2Spec.1.not_ge hCardLe

/-- Internal club subset of `M.modelOmegaTwo.toZFSet` inside `M`. -/
def IsModelClubOmegaTwo (M : ZFClass.{u}) (C : ZFSet.{u}) : Prop :=
  C ∈ M ∧ C ⊆ M.modelOmegaTwo.toZFSet ∧
  (∀ α ∈ M.modelOmegaTwo.toZFSet, ∃ β ∈ C, α ∈ β) ∧
  (∀ δ ∈ M.modelOmegaTwo.toZFSet, δ ≠ ∅ →
    (∀ α ∈ δ, ∃ β ∈ C, α ∈ β ∧ β ∈ δ) → δ ∈ C)

/-- Internal stationary subset of `M.modelOmegaTwo.toZFSet` inside `M`. -/
def IsModelStationaryOmegaTwo (M : ZFClass.{u}) (E : ZFSet.{u}) : Prop :=
  E ∈ M ∧ E ⊆ M.modelOmegaTwo.toZFSet ∧ ∀ C, IsModelClubOmegaTwo M C → ∃ ξ ∈ E, ξ ∈ C

/-- Every internal stationary subset of `M.modelOmegaTwo.toZFSet` is unbounded in
`M.modelOmegaTwo.toZFSet`. -/
theorem IsModelStationaryOmegaTwo.unbounded {M : ZFClass.{u}} (hZF : M.IsZFModel)
    {E : ZFSet.{u}} (hE : IsModelStationaryOmegaTwo M E) :
    ∀ α ∈ M.modelOmegaTwo.toZFSet, ∃ ξ ∈ E, α ∈ ξ := by
  let htr := hZF.isTransitiveClass
  have hωSpec := hZF.modelOmegaOne_spec
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hωSpec.2.1.1
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  intro α hα
  let Cα := M.modelOmegaTwo.toZFSet.sep fun β ↦ α ∈ β
  have hCαM : M.modelOmegaTwo.toZFSet.sep (fun β ↦ α ∈ β) ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Matrix.cons_val_zero]; rfl)
      ((StDef.of_mem (0 : Fin 2) (1 : Fin 2)).fix ⟨α, htr.mem_of_mem hω2M hα⟩)).sep_mem
      htr hZF.satisfiesComprehension hω2M
  have hCαClub : IsModelClubOmegaTwo M Cα := by
    refine ⟨hCαM, ZFSet.sep_subset, fun β hβ ↦ ?_, fun δ hδ hne hlim ↦ ?_⟩
    · obtain ⟨αo, hαLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
      obtain ⟨βo, hβLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
      let ζ := max αo βo + 1
      have hωLe : Ordinal.omega0 ≤ M.modelOmegaTwo := (hωSpec.1.trans hω2Spec.1).le
      have hζLt : ζ < M.modelOmegaTwo :=
        (hZF.stSuccLimit_of_isInnerModelCardinal hωLe hω2Card).succ_lt (max_lt hαLt hβLt)
      exact ⟨ζ.toZFSet, ZFSet.mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hζLt,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left αo βo).trans_lt (lt_add_one _))⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right αo βo).trans_lt (lt_add_one _))⟩
    · obtain ⟨α', hα'C, _, hα'δ⟩ := hlim α (by
        by_contra hno
        obtain ⟨αo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
        obtain ⟨δo, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hδ
        have hle : δo ≤ αo := not_lt.mp fun hlt ↦ hno (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
        have hδo0 : δo ≠ 0 := fun h0 ↦ hne (h0 ▸ Ordinal.toZFSet_zero)
        have h0δ : (∅ : ZFSet.{u}) ∈ δo.toZFSet :=
          Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (pos_iff_ne_zero.mpr hδo0)
        obtain ⟨β₀, hβ₀C, _, hβ₀δ⟩ := hlim ∅ h0δ
        have hβ₀Gt : αo.toZFSet ∈ β₀ := (ZFSet.mem_sep.mp hβ₀C).2
        have hαδ : αo.toZFSet ∈ δo.toZFSet :=
          (ZFSet.isOrdinal_toZFSet δo).isTransitive.mem_trans hβ₀Gt hβ₀δ
        exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hαδ).not_ge hle)
      obtain ⟨δo, _, hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hδ
      exact ZFSet.mem_sep.mpr ⟨hδ, hδEq ▸ (ZFSet.isOrdinal_toZFSet δo).isTransitive.mem_trans
        (ZFSet.mem_sep.mp hα'C).2 (hδEq ▸ hα'δ)⟩
  obtain ⟨ξ, hξE, hξC⟩ := hE.2.2 Cα hCαClub
  exact ⟨ξ, hξE, (ZFSet.mem_sep.mp hξC).2⟩

/-- Diagonal intersection `△_{γ < ω_2^M} C_γ` inside `M`. -/
noncomputable def diagInterOmegaTwo (M : ZFClass.{u}) (Cfam : ZFSet.{u}) : ZFSet.{u} :=
  M.modelOmegaTwo.toZFSet.sep fun ξ ↦ ∀ γ ∈ ξ, ξ ∈ ZFSet.zfApp Cfam γ

/-- Inside any transitive `ZFC` model `M`, the diagonal intersection of an `ω_2^M`-indexed
family of internal clubs in `ω_2^M` is again an internal club in `ω_2^M`. -/
theorem isModelClubOmegaTwo_diagInter {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {Cfam : ZFSet.{u}} (hCfamM : Cfam ∈ M)
    (hCfamFunc : ZFSet.IsFunc M.modelOmegaTwo.toZFSet
      (M.powersetIn M.modelOmegaTwo.toZFSet) Cfam)
    (hCfamClub : ∀ γ ∈ M.modelOmegaTwo.toZFSet, IsModelClubOmegaTwo M (ZFSet.zfApp Cfam γ)) :
    IsModelClubOmegaTwo M (diagInterOmegaTwo M Cfam) := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω1Card : M.IsInnerModelCardinal M.modelOmegaOne := hωSpec.2.1
  have hω1M : M.modelOmegaOne.toZFSet ∈ M := hω1Card.1
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hω1M
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  have hω2Reg : M.IsInnerModelRegularCardinal M.modelOmegaTwo :=
    hM.stInnerModelRegCardinal_innerModelOrdSuccCard hωSpec.1.le hω1Card
  have hωLeω2 : Ordinal.omega0 ≤ M.modelOmegaTwo := (hωSpec.1.trans hω2Spec.1).le
  have hω2Lim := hZF.stSuccLimit_of_isInnerModelCardinal hωLeω2 hω2Card
  have hDiagM : M.modelOmegaTwo.toZFSet.sep (fun ξ ↦ ∀ γ ∈ ξ, ξ ∈ ZFSet.zfApp Cfam γ) ∈ M := by
    have hEq : M.modelOmegaTwo.toZFSet.sep (fun ξ ↦ ∀ γ ∈ ξ, ξ ∈ ZFSet.zfApp Cfam γ) =
        M.modelOmegaTwo.toZFSet.sep (fun ξ ↦
          ξ ∈ M.modelOmegaTwo.toZFSet ∧ ∀ γ ∈ ξ, ξ ∈ ZFSet.zfApp Cfam γ) := by
      ext ξ; simp only [ZFSet.mem_sep]; tauto
    rw [hEq]
    exact (StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine and_congr_right fun hξΩ2 ↦ ⟨fun h γ hγξ ↦ ?_, fun h γ hγξ ↦ ?_⟩
        · have hγΩ2 : γ.1 ∈ M.modelOmegaTwo.toZFSet :=
            (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγξ hξΩ2
          have hmem := isFunc_pair_zfApp_mem hCfamFunc hγΩ2
          exact ⟨⟨ZFSet.zfApp Cfam γ.1, pair_right_mem htr (htr.mem_of_mem hCfamM hmem)⟩,
            hmem, h γ.1 hγξ⟩
        · have hγM : γ ∈ M := htr.mem_of_mem (xs 0).2 hγξ
          obtain ⟨C, hγC, hξC⟩ := h ⟨γ, hγM⟩ hγξ
          rwa [zfApp_eq_of_isPartialFunc hCfamFunc.isPartialFunc hγC]) <|
      (StDef.of_mem_const 0 ⟨_, hω2M⟩).and <|
      StDef.all <| (StDef.of_mem 0 1).imp <| StDef.ex <|
        (stDef_pairMem_const htr ⟨Cfam, hCfamM⟩ 1 0).and (StDef.of_mem 2 0)).sep_mem
      htr hcomp hω2M
  refine ⟨hDiagM, ZFSet.sep_subset, fun α₀ hα₀ ↦ ?_, fun δ hδ hne hlim ↦ ?_⟩
  · -- Unboundedness via `nextMap`, `stepMap`, and `ω`-recursion
    obtain ⟨α₀o, hα₀Lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα₀
    let PNext : ZFSet.{u} → ZFSet.{u} → Prop := fun p η ↦
      ∃ γ β C : ZFSet.{u}, p = ZFSet.pair γ β ∧ ZFSet.pair γ C ∈ Cfam ∧ β ∈ η ∧ η ∈ C
    have hPNext : M.StDef 2 (fun xs ↦ PNext (xs 0).1 (xs 1).1) :=
      StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨γ, β, C, hp, hC, hβη, hηC⟩ ↦ ⟨⟨γ, pair_left_mem htr (hp ▸ (xs 0).2)⟩,
            ⟨β, pair_right_mem htr (hp ▸ (xs 0).2)⟩,
            ⟨C, pair_right_mem htr (htr.mem_of_mem hCfamM hC)⟩, hp, hC, hβη, hηC⟩,
            fun ⟨γ, β, C, hp, hC, hβη, hηC⟩ ↦ ⟨γ.1, β.1, C.1, hp, hC, hβη, hηC⟩⟩) <|
        StDef.ex <| StDef.ex <| StDef.ex <|
          ((isDef_isPair htr).relabel (![2, 1, 3] : Fin 3 → Fin 5)).and <|
          (stDef_pairMem_const htr ⟨Cfam, hCfamM⟩ 2 0).and <|
          (StDef.of_mem 1 4).and (StDef.of_mem 4 0)
    obtain ⟨nextMap, hnextM, hnextFunc, hnextSpec⟩ := exists_least_ord_in_model hZF hω2M
      (hrud.prod_mem hω2M hω2M) hPNext (fun p hp ↦ by
        obtain ⟨γ, hγ, β, hβ, rfl⟩ := ZFSet.mem_prod.mp hp
        obtain ⟨η, hηC, hβη⟩ := (hCfamClub γ hγ).2.2.1 β hβ
        exact ⟨η, (hCfamClub γ hγ).2.1 hηC, γ, β, ZFSet.zfApp Cfam γ, rfl,
          isFunc_pair_zfApp_mem hCfamFunc hγ, hβη, hηC⟩)
    let PStep : ZFSet.{u} → ZFSet.{u} → Prop := fun β η ↦
      β ∈ η ∧ ∀ γ ∈ β, ∃ w : ZFSet.{u}, ZFSet.pair (ZFSet.pair γ β) w ∈ nextMap ∧ w ∈ η
    have hPStep : M.StDef 2 (fun xs ↦ PStep (xs 0).1 (xs 1).1) :=
      StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          refine and_congr_right fun _ ↦ ⟨fun h γ hγβ ↦ ?_, fun h γ hγβ ↦ ?_⟩
          · obtain ⟨w, hwN, hwη⟩ := h γ.1 hγβ
            exact ⟨⟨ZFSet.pair γ.1 (xs 0).1, hrud.pair_mem γ.2 (xs 0).2⟩,
              ⟨w, pair_right_mem htr (htr.mem_of_mem hnextM hwN)⟩, rfl, hwN, hwη⟩
          · obtain ⟨q, w, hqEq, hwN, hwη⟩ := h ⟨γ, htr.mem_of_mem (xs 0).2 hγβ⟩ hγβ
            exact ⟨w.1, hqEq ▸ hwN, hwη⟩) <|
        (StDef.of_mem 0 1).and <| StDef.all <| (StDef.of_mem 0 1).imp <| StDef.ex <| StDef.ex <|
          ((isDef_isPair htr).relabel (![2, 3, 1] : Fin 3 → Fin 5)).and <|
          (stDef_pairMem_const htr ⟨nextMap, hnextM⟩ 1 0).and (StDef.of_mem 0 4)
    obtain ⟨stepMap, hstepM, hstepFunc, hstepSpec⟩ := exists_least_ord_in_model hZF hω2M hω2M
      hPStep (fun β hβ ↦ by
        obtain ⟨βo, hβoLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        by_cases hβo0 : βo = 0
        · subst hβo0
          have h1Lt : (1 : Ordinal.{u}) < M.modelOmegaTwo := by
            rw [← Nat.cast_one]
            exact (Ordinal.natCast_lt_omega0 1).trans (hωSpec.1.trans hω2Spec.1)
          exact ⟨(1 : Ordinal.{u}).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1Lt,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one,
            fun γ hγ ↦ (ZFSet.notMem_empty γ (Ordinal.toZFSet_zero ▸ hγ)).elim⟩
        · have hβoM : βo.toZFSet ∈ M := htr.mem_of_mem hω2M hβ
          let gβ := (βo.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun q ↦
            ∃ γ w : M, q = ZFSet.pair γ.1 w.1 ∧
              ZFSet.pair (ZFSet.pair γ.1 βo.toZFSet) w.1 ∈ nextMap
          have hgβM : gβ ∈ M :=
            (StDef.congr (fun xs ↦ by
                simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val]
                exact ⟨fun ⟨γ, w, hp, hn⟩ ↦ ⟨⟨ZFSet.pair γ.1 βo.toZFSet,
                    hrud.pair_mem γ.2 hβoM⟩, γ, w, hp, rfl, hn⟩,
                  fun ⟨p, γ, w, hp, hpEq, hn⟩ ↦ ⟨γ, w, hp, hpEq ▸ hn⟩⟩) <|
              StDef.ex <| StDef.ex <| StDef.ex <|
                ((isDef_isPair htr).relabel (![1, 0, 3] : Fin 3 → Fin 4)).and <|
                (((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).fix
                  ⟨βo.toZFSet, hβoM⟩).relabel (![1, 2] : Fin 2 → Fin 4) |>.and
                (stDef_pairMem_const htr ⟨nextMap, hnextM⟩ 2 0)).sep_mem
              htr hcomp (hrud.prod_mem hβoM hω2M)
          have hgβFunc : ZFSet.IsFunc βo.toZFSet M.modelOmegaTwo.toZFSet gβ := by
            refine ⟨ZFSet.sep_subset, fun γ hγβ ↦ ?_⟩
            have hγΩ2 : γ ∈ M.modelOmegaTwo.toZFSet :=
              (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγβ hβ
            have hpΩ2 : ZFSet.pair γ βo.toZFSet ∈
                M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet :=
              ZFSet.pair_mem_prod.mpr ⟨hγΩ2, hβ⟩
            have hmem := isFunc_pair_zfApp_mem hnextFunc hpΩ2
            have hwΩ2 := (ZFSet.pair_mem_prod.mp (hnextFunc.1 hmem)).2
            refine ⟨ZFSet.zfApp nextMap (ZFSet.pair γ βo.toZFSet),
              ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hγβ, hwΩ2⟩,
                ⟨γ, htr.mem_of_mem hβoM hγβ⟩, ⟨_, htr.mem_of_mem hω2M hwΩ2⟩, rfl, hmem⟩,
              fun w' hw' ↦ ?_⟩
            obtain ⟨_, _, _, hpEq, hn'⟩ := ZFSet.mem_sep.mp hw'
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
            exact hnextFunc.isPartialFunc.2 _ _ _ hn' hmem
          obtain ⟨δ₀, hδ₀Lt, hδ₀Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg
            hβoLt hgβM hgβFunc
          let η := (max βo δ₀ + 1).toZFSet
          have hηLt : max βo δ₀ + 1 < M.modelOmegaTwo :=
            hω2Lim.succ_lt (max_lt hβoLt hδ₀Lt)
          refine ⟨η, Ordinal.toZFSet_mem_toZFSet_iff.mpr hηLt,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left _ _).trans_lt (lt_add_one _)),
            fun γ hγβ ↦ ?_⟩
          have hγΩ2 : γ ∈ M.modelOmegaTwo.toZFSet :=
            (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγβ hβ
          have hpΩ2 : ZFSet.pair γ βo.toZFSet ∈
              M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet :=
            ZFSet.pair_mem_prod.mpr ⟨hγΩ2, hβ⟩
          have hmem := isFunc_pair_zfApp_mem hnextFunc hpΩ2
          have hwΩ2 := (ZFSet.pair_mem_prod.mp (hnextFunc.1 hmem)).2
          have hwInδ₀ := hδ₀Bnd γ hγβ _ (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hγβ, hwΩ2⟩,
            ⟨γ, htr.mem_of_mem hβoM hγβ⟩, ⟨_, htr.mem_of_mem hω2M hwΩ2⟩, rfl, hmem⟩)
          exact ⟨ZFSet.zfApp nextMap (ZFSet.pair γ βo.toZFSet), hmem,
            (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hwInδ₀
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right _ _).trans_lt (lt_add_one _)))⟩)
    -- Define `ω`-sequence `seq` with `α₀o < seq(0)` and `stepMap(seq(n)) < seq(n+1)`
    have hωM := hZF.stOmg0_toZFSet_mem
    let PBase := M.powersetIn (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet)
    have hPBaseM : PBase ∈ M := hZF.powersetIn_mem (hrud.prod_mem hωM hω2M)
    let PG : ZFSet.{u} → ZFSet.{u} → Prop := fun h η ↦
      (∀ k v₁ v₂ : ZFSet.{u}, ZFSet.pair k v₁ ∈ h → ZFSet.pair k v₂ ∈ h → v₁ = v₂) →
        α₀o.toZFSet ∈ η ∧
        ∀ k v w : ZFSet.{u}, ZFSet.pair k v ∈ h → ZFSet.pair v w ∈ stepMap → w ∈ η
    have hPG : M.StDef 2 (fun xs ↦ PG (xs 0).1 (xs 1).1) :=
      StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          refine imp_congr ⟨fun h (k v₁ v₂ : M) h1 h2 ↦ Subtype.ext (h k.1 v₁.1 v₂.1 h1 h2),
            fun h k v₁ v₂ h1 h2 ↦ congrArg Subtype.val
              (h ⟨k, pair_left_mem htr (htr.mem_of_mem (xs 0).2 h1)⟩
                ⟨v₁, pair_right_mem htr (htr.mem_of_mem (xs 0).2 h1)⟩
                ⟨v₂, pair_right_mem htr (htr.mem_of_mem (xs 0).2 h2)⟩ h1 h2)⟩
            (and_congr_right fun _ ↦ ⟨fun h (k v w : M) h1 h2 ↦ h k.1 v.1 w.1 h1 h2,
              fun h k v w h1 h2 ↦
                h ⟨k, pair_left_mem htr (htr.mem_of_mem (xs 0).2 h1)⟩
                  ⟨v, pair_right_mem htr (htr.mem_of_mem (xs 0).2 h1)⟩
                  ⟨w, pair_right_mem htr (htr.mem_of_mem hstepM h2)⟩ h1 h2⟩)) <|
        (StDef.all <| StDef.all <| StDef.all <|
          ((isDef_pairMem htr).relabel (![2, 1, 3] : Fin 3 → Fin 5)).imp <|
          ((isDef_pairMem htr).relabel (![2, 0, 3] : Fin 3 → Fin 5)).imp <|
          (StDef.of_eq 1 0)).imp <|
        ((((StDef.of_mem (0 : Fin 2) (1 : Fin 2)).fix
          ⟨α₀o.toZFSet, htr.mem_of_mem hω2M hα₀⟩).relabel (![1] : Fin 1 → Fin 2))).and <|
        StDef.all <| StDef.all <| StDef.all <|
          ((isDef_pairMem htr).relabel (![2, 1, 3] : Fin 3 → Fin 5)).imp <|
          (stDef_pairMem_const htr ⟨stepMap, hstepM⟩ 1 0).imp <|
          (StDef.of_mem 0 4)
    obtain ⟨G, hGM, hGFunc, hGSpec⟩ := exists_least_ord_in_model hZF hω2M hPBaseM hPG (fun h hh ↦ by
      by_cases hpf : ∀ k v₁ v₂ : ZFSet.{u}, ZFSet.pair k v₁ ∈ h → ZFSet.pair k v₂ ∈ h → v₁ = v₂
      · have hhM : h ∈ M := (mem_powersetIn_iff.mp hh).2
        let fh := (Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun q ↦
          ∃ k w : M, q = ZFSet.pair k.1 w.1 ∧
            ((∃ v : M, ZFSet.pair k.1 v.1 ∈ h ∧ ZFSet.pair v.1 w.1 ∈ stepMap) ∨
             ((∀ v : M, ZFSet.pair k.1 v.1 ∉ h) ∧ w.1 = ∅))
        have hfhM : fh ∈ M :=
          (StDef.congr (fun xs ↦ by
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val, Subtype.ext_iff]) <|
            StDef.ex <| StDef.ex <|
              ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
              ((StDef.ex <|
                (stDef_pairMem_const htr ⟨h, hhM⟩ 2 0).and
                (stDef_pairMem_const htr ⟨stepMap, hstepM⟩ 0 1)).or
               ((StDef.all ((stDef_pairMem_const htr ⟨h, hhM⟩ 2 0).not)).and
                (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩)))).sep_mem
            htr hcomp (hrud.prod_mem hωM hω2M)
        have h0ω2 : (∅ : ZFSet.{u}) ∈ M.modelOmegaTwo.toZFSet :=
          Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1))
        have hfhFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet M.modelOmegaTwo.toZFSet fh := by
          refine ⟨ZFSet.sep_subset, fun k hkω ↦ ?_⟩
          by_cases hex : ∃ v, ZFSet.pair k v ∈ h
          · obtain ⟨v, hkv⟩ := hex
            have hvΩ2 := (ZFSet.pair_mem_prod.mp ((mem_powersetIn_iff.mp hh).1 hkv)).2
            have hvw := isFunc_pair_zfApp_mem hstepFunc hvΩ2
            have hwΩ2 := (ZFSet.pair_mem_prod.mp (hstepFunc.1 hvw)).2
            refine ⟨ZFSet.zfApp stepMap v, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hkω, hwΩ2⟩,
                ⟨k, htr.mem_of_mem hωM hkω⟩, ⟨_, htr.mem_of_mem hω2M hwΩ2⟩, rfl,
                .inl ⟨⟨v, htr.mem_of_mem hω2M hvΩ2⟩, hkv, hvw⟩⟩, fun w' hw' ↦ ?_⟩
            obtain ⟨_, _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hw'
            obtain ⟨ek, rfl⟩ := ZFSet.pair_injective hpEq
            subst ek
            rcases hdisj with ⟨v', hkv', hvw'⟩ | ⟨hno, _⟩
            · rw [hpf _ v'.1 v hkv' hkv] at hvw'
              exact hstepFunc.isPartialFunc.2 v _ _ hvw' hvw
            · exact (hno ⟨v, htr.mem_of_mem hω2M hvΩ2⟩ hkv).elim
          · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hkω, h0ω2⟩,
                ⟨k, htr.mem_of_mem hωM hkω⟩, ⟨∅, hrud.empty_mem⟩, rfl,
                .inr ⟨fun v hkv ↦ hex ⟨v.1, hkv⟩, rfl⟩⟩, fun w' hw' ↦ ?_⟩
            obtain ⟨_, _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hw'
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
            rcases hdisj with ⟨v', hkv', _⟩ | ⟨_, hw0⟩
            · exact (hex ⟨v'.1, hkv'⟩).elim
            · exact hw0
        obtain ⟨δ₀, hδ₀Lt, hδ₀Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg
          (hωSpec.1.trans hω2Spec.1) hfhM hfhFunc
        let η := (max α₀o δ₀ + 1).toZFSet
        have hηLt : max α₀o δ₀ + 1 < M.modelOmegaTwo := hω2Lim.succ_lt (max_lt hα₀Lt hδ₀Lt)
        refine ⟨η, Ordinal.toZFSet_mem_toZFSet_iff.mpr hηLt, fun _ ↦
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left _ _).trans_lt (lt_add_one _)),
           fun k v w hkv hvw ↦ ?_⟩⟩
        have hkω := (ZFSet.pair_mem_prod.mp ((mem_powersetIn_iff.mp hh).1 hkv)).1
        have hvΩ2 := (ZFSet.pair_mem_prod.mp ((mem_powersetIn_iff.mp hh).1 hkv)).2
        have hwΩ2 := (ZFSet.pair_mem_prod.mp (hstepFunc.1 hvw)).2
        have hwInδ₀ := hδ₀Bnd k hkω w (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hkω, hwΩ2⟩,
          ⟨k, htr.mem_of_mem hωM hkω⟩, ⟨w, htr.mem_of_mem hω2M hwΩ2⟩, rfl,
          .inl ⟨⟨v, htr.mem_of_mem hω2M hvΩ2⟩, hkv, hvw⟩⟩)
        exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hwInδ₀
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right _ _).trans_lt (lt_add_one _)))
      · exact ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Ordinal.omega0_pos.trans (hωSpec.1.trans hω2Spec.1)), fun h ↦ (hpf h).elim⟩)
    obtain ⟨seq, hseqM, hseqFunc, hseqRec⟩ := exists_ord_rec_in_model hZF hωM hω2M hGM hGFunc
    have hseqProp : ∀ n : ℕ,
        α₀o.toZFSet ∈ ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet ∧
        ZFSet.zfApp stepMap (ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet) ∈
          ZFSet.zfApp seq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by
      intro n
      have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
      have hn1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
      have hpfRes : ∀ m : ℕ, ∀ k v₁ v₂ : ZFSet.{u},
          ZFSet.pair k v₁ ∈ ZFSet.funcRestrict seq (m : Ordinal.{u}).toZFSet →
          ZFSet.pair k v₂ ∈ ZFSet.funcRestrict seq (m : Ordinal.{u}).toZFSet → v₁ = v₂ :=
        fun _ k v₁ v₂ h1 h2 ↦ hseqFunc.isPartialFunc.2 k v₁ v₂
          (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
      have hResSub : ∀ m : ℕ, ZFSet.funcRestrict seq (m : Ordinal.{u}).toZFSet ⊆
          Ordinal.omega0.toZFSet.prod M.modelOmegaTwo.toZFSet := by
        intro m z hz
        obtain ⟨k, v, rfl⟩ := hseqFunc.isPartialFunc.1 z
          (ZFSet.mem_sep.mp hz).1
        exact hseqFunc.1 (ZFSet.pair_mem_funcRestrict_iff.mp hz).1
      have h0 := (hGSpec (ZFSet.funcRestrict seq (n : Ordinal.{u}).toZFSet)
        (mem_powersetIn_iff.mpr ⟨hResSub n,
          hZF.funcRestrict_mem hseqM (htr.mem_of_mem hωM hnω)⟩)).1 (hpfRes n)
      rw [← hseqRec _ hnω] at h0
      have h1 := (hGSpec (ZFSet.funcRestrict seq ((n + 1 : ℕ) : Ordinal.{u}).toZFSet)
        (mem_powersetIn_iff.mpr ⟨hResSub (n + 1),
          hZF.funcRestrict_mem hseqM (htr.mem_of_mem hωM hn1ω)⟩)).1 (hpfRes (n + 1))
      rw [← hseqRec _ hn1ω] at h1
      refine ⟨h0.1, h1.2 (n : Ordinal.{u}).toZFSet _ _ ?_
        (isFunc_pair_zfApp_mem hstepFunc
          (ZFSet.pair_mem_prod.mp (hseqFunc.1 (isFunc_pair_zfApp_mem hseqFunc hnω))).2)⟩
      exact ZFSet.pair_mem_funcRestrict_iff.mpr ⟨isFunc_pair_zfApp_mem hseqFunc hnω,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩
    have hseqMono : ∀ n m : ℕ, n ≤ m →
        ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet ⊆ ZFSet.zfApp seq (m : Ordinal.{u}).toZFSet := by
      intro n m hnm
      induction hnm with
      | refl => exact Subset.rfl
      | step _ ih =>
        rename_i k _
        have hkω : (k : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 k)
        have hskΩ2 := (ZFSet.pair_mem_prod.mp (hseqFunc.1 (isFunc_pair_zfApp_mem hseqFunc hkω))).2
        have hstep1 := (hstepSpec _ hskΩ2).1.1
        have hstep2 := (hseqProp k).2
        obtain ⟨ok, _, hokEq⟩ := Ordinal.mem_toZFSet_iff.mp hskΩ2
        obtain ⟨osk, _, hoskEq⟩ := Ordinal.mem_toZFSet_iff.mp
          (ZFSet.pair_mem_prod.mp (hstepFunc.1 (isFunc_pair_zfApp_mem hstepFunc hskΩ2))).2
        have hk1ω : ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (k + 1))
        obtain ⟨ok1, _, hok1Eq⟩ := Ordinal.mem_toZFSet_iff.mp
          (ZFSet.pair_mem_prod.mp (hseqFunc.1 (isFunc_pair_zfApp_mem hseqFunc hk1ω))).2
        have hlt1 : ok < osk :=
          Ordinal.toZFSet_mem_toZFSet_iff.mp (hokEq ▸ hoskEq ▸ hstep1)
        have hlt2 : osk < ok1 :=
          Ordinal.toZFSet_mem_toZFSet_iff.mp (hoskEq ▸ hok1Eq ▸ hstep2)
        refine ih.trans fun z hz ↦ ?_
        rw [← hokEq] at hz
        rw [← hok1Eq]
        exact (ZFSet.isOrdinal_toZFSet ok1).isTransitive.mem_trans hz
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hlt1.trans hlt2))
    obtain ⟨δ₀, hδ₀Lt, hδ₀Bnd⟩ := hZF.bdd_of_isInnerModelRegularCardinal hω2Reg
      (hωSpec.1.trans hω2Spec.1) hseqM hseqFunc
    let δ := ZFSet.sUnion (ZFSet.ran seq)
    have hδSubδ₀ : δ ⊆ δ₀.toZFSet := by
      intro z hz
      obtain ⟨y, hyRan, hzy⟩ := ZFSet.mem_sUnion.mp hz
      obtain ⟨k, hky⟩ := ZFSet.mem_ran_iff.mp hyRan
      have hkω := (ZFSet.pair_mem_prod.mp (hseqFunc.1 hky)).1
      exact (ZFSet.isOrdinal_toZFSet δ₀).isTransitive.mem_trans hzy (hδ₀Bnd k hkω y hky)
    let SSup : Set Ordinal.{u} := {ζ : Ordinal.{u} | δ ⊆ ζ.toZFSet}
    have hSSupNe : SSup.Nonempty := ⟨δ₀, hδSubδ₀⟩
    let δo := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) SSup hSSupNe
    have hδSubδo : δ ⊆ δo.toZFSet :=
      WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) SSup hSSupNe
    have hδoLe : δo ≤ δ₀ :=
      WellFoundedLT.min_le hδSubδ₀
    have hδEq : δ = δo.toZFSet := by
      refine ZFSet.ext fun z ↦ ⟨fun hz ↦ hδSubδo hz, fun hz ↦ ?_⟩
      obtain ⟨ζ, hζLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      by_contra hnotδ
      have hSubζ : δ ⊆ ζ.toZFSet := by
        intro u hu
        obtain ⟨y, hyRan, huy⟩ := ZFSet.mem_sUnion.mp hu
        obtain ⟨k, hky⟩ := ZFSet.mem_ran_iff.mp hyRan
        obtain ⟨oy, _, hoyEq⟩ := Ordinal.mem_toZFSet_iff.mp
          (ZFSet.pair_mem_prod.mp (hseqFunc.1 hky)).2
        have hySubδ : y ⊆ δ := fun w hw ↦ ZFSet.mem_sUnion.mpr ⟨y, hyRan, hw⟩
        have hoyLe : oy ≤ ζ := not_lt.mp fun hgt ↦
          hnotδ (hySubδ (hoyEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt))
        obtain ⟨ou, houLt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hoyEq.symm ▸ huy)
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (houLt.trans_le hoyLe)
      exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) SSup hSubζ hζLt
    have hδΩ2 : δ ∈ M.modelOmegaTwo.toZFSet :=
      hδEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδoLe.trans_lt hδ₀Lt)
    have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
    have hα₀δ : α₀o.toZFSet ∈ δ := by
      have h0Prop := (hseqProp 0).1
      rw [Nat.cast_zero, Ordinal.toZFSet_zero] at h0Prop
      exact ZFSet.mem_sUnion.mpr ⟨ZFSet.zfApp seq ∅,
        ZFSet.mem_ran_iff.mpr ⟨∅, isFunc_pair_zfApp_mem hseqFunc h0ω⟩, h0Prop⟩
    have hδne : δ ≠ ∅ := fun h0 ↦ ZFSet.notMem_empty _ (h0 ▸ hα₀δ)
    refine ⟨δ, ZFSet.mem_sep.mpr ⟨hδΩ2, fun γ hγδ ↦ ?_⟩, hα₀δ⟩
    have hγΩ2 : γ ∈ M.modelOmegaTwo.toZFSet :=
      (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγδ hδΩ2
    obtain ⟨y₀, hy₀Ran, hγy₀⟩ := ZFSet.mem_sUnion.mp hγδ
    obtain ⟨k₀, hk₀y₀⟩ := ZFSet.mem_ran_iff.mp hy₀Ran
    obtain ⟨o₀, ho₀Lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
      (ZFSet.pair_mem_prod.mp (hseqFunc.1 hk₀y₀)).1
    obtain ⟨n₀, rfl⟩ := Ordinal.lt_omega0.mp ho₀Lt
    have hy₀Eq : ZFSet.zfApp seq (n₀ : Ordinal.{u}).toZFSet = y₀ :=
      zfApp_eq_of_isPartialFunc hseqFunc.isPartialFunc hk₀y₀
    refine (hCfamClub γ hγΩ2).2.2.2 δ hδΩ2 hδne fun α hαδ ↦ ?_
    obtain ⟨y₁, hy₁Ran, hαy₁⟩ := ZFSet.mem_sUnion.mp hαδ
    obtain ⟨k₁, hk₁y₁⟩ := ZFSet.mem_ran_iff.mp hy₁Ran
    obtain ⟨o₁, ho₁Lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
      (ZFSet.pair_mem_prod.mp (hseqFunc.1 hk₁y₁)).1
    obtain ⟨n₁, rfl⟩ := Ordinal.lt_omega0.mp ho₁Lt
    have hy₁Eq : ZFSet.zfApp seq (n₁ : Ordinal.{u}).toZFSet = y₁ :=
      zfApp_eq_of_isPartialFunc hseqFunc.isPartialFunc hk₁y₁
    let m := max n₀ n₁
    have hmω : (m : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 m)
    have hsmΩ2 := (ZFSet.pair_mem_prod.mp (hseqFunc.1 (isFunc_pair_zfApp_mem hseqFunc hmω))).2
    have hγsm : γ ∈ ZFSet.zfApp seq (m : Ordinal.{u}).toZFSet :=
      hseqMono n₀ m (le_max_left _ _) (hy₀Eq.symm ▸ hγy₀)
    have hαsm : α ∈ ZFSet.zfApp seq (m : Ordinal.{u}).toZFSet :=
      hseqMono n₁ m (le_max_right _ _) (hy₁Eq.symm ▸ hαy₁)
    obtain ⟨γ', β', C', hpEq, hγC', hsmNext, hnextC'⟩ :=
      (hnextSpec (ZFSet.pair γ (ZFSet.zfApp seq (m : Ordinal.{u}).toZFSet))
        (ZFSet.pair_mem_prod.mpr ⟨hγΩ2, hsmΩ2⟩)).1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
    have hC'Eq : ZFSet.zfApp Cfam γ = C' :=
      zfApp_eq_of_isPartialFunc hCfamFunc.isPartialFunc hγC'
    obtain ⟨w', hw'N, hw'Step⟩ := (hstepSpec _ hsmΩ2).1.2 γ hγsm
    have hw'Eq :
        w' = ZFSet.zfApp nextMap (ZFSet.pair γ (ZFSet.zfApp seq (m : Ordinal.{u}).toZFSet)) :=
      (zfApp_eq_of_isPartialFunc hnextFunc.isPartialFunc hw'N).symm
    have hm1ω : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (m + 1))
    obtain ⟨om1, _, hom1Eq⟩ := Ordinal.mem_toZFSet_iff.mp
      (ZFSet.pair_mem_prod.mp (hseqFunc.1 (isFunc_pair_zfApp_mem hseqFunc hm1ω))).2
    have hnextInSm1 :
        ZFSet.zfApp nextMap (ZFSet.pair γ (ZFSet.zfApp seq (m : Ordinal.{u}).toZFSet)) ∈
          ZFSet.zfApp seq ((m + 1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [← hom1Eq]
      exact (ZFSet.isOrdinal_toZFSet om1).isTransitive.mem_trans (hw'Eq ▸ hw'Step)
        (hom1Eq ▸ (hseqProp m).2)
    have hnextInδ :
        ZFSet.zfApp nextMap (ZFSet.pair γ (ZFSet.zfApp seq (m : Ordinal.{u}).toZFSet)) ∈ δ :=
      ZFSet.mem_sUnion.mpr ⟨ZFSet.zfApp seq ((m + 1 : ℕ) : Ordinal.{u}).toZFSet,
        ZFSet.mem_ran_iff.mpr ⟨_, isFunc_pair_zfApp_mem hseqFunc hm1ω⟩, hnextInSm1⟩
    obtain ⟨onext, _, honextEq⟩ := Ordinal.mem_toZFSet_iff.mp
      (ZFSet.pair_mem_prod.mp (hnextFunc.1 (isFunc_pair_zfApp_mem hnextFunc
        (ZFSet.pair_mem_prod.mpr ⟨hγΩ2, hsmΩ2⟩)))).2
    refine ⟨_, hC'Eq ▸ hnextC', ?_, hnextInδ⟩
    rw [← honextEq]
    exact (ZFSet.isOrdinal_toZFSet onext).isTransitive.mem_trans hαsm (honextEq ▸ hsmNext)
  · -- Closedness of diagonal intersection
    refine ZFSet.mem_sep.mpr ⟨hδ, fun γ hγδ ↦ ?_⟩
    have hγΩ2 : γ ∈ M.modelOmegaTwo.toZFSet :=
      (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγδ hδ
    obtain ⟨δo, _, hδEq⟩ := Ordinal.mem_toZFSet_iff.mp hδ
    obtain ⟨γo, _, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp (hδEq ▸ hγδ)
    refine (hCfamClub γ hγΩ2).2.2.2 δ hδ hne fun α hαδ ↦ ?_
    obtain ⟨αo, _, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp (hδEq ▸ hαδ)
    have hαLtδ : αo < δo := Ordinal.toZFSet_mem_toZFSet_iff.mp (hαEq ▸ hδEq ▸ hαδ)
    have hγLtδ : γo < δo := Ordinal.toZFSet_mem_toZFSet_iff.mp (hγEq ▸ hδEq ▸ hγδ)
    let ζ := max αo γo
    have hζδ : ζ.toZFSet ∈ δ :=
      hδEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (max_lt hαLtδ hγLtδ)
    obtain ⟨β, hβΔ, hζβ, hβδ⟩ := hlim ζ.toZFSet hζδ
    obtain ⟨βo, _, hβEq⟩ := Ordinal.mem_toZFSet_iff.mp
      ((ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hβδ hδ)
    have hζLtβ : ζ < βo := Ordinal.toZFSet_mem_toZFSet_iff.mp (hβEq ▸ hζβ)
    have hαβ : α ∈ β := hαEq ▸ hβEq ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_left _ _).trans_lt hζLtβ)
    have hγβ : γ ∈ β := hγEq ▸ hβEq ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ((le_max_right _ _).trans_lt hζLtβ)
    exact ⟨β, (ZFSet.mem_sep.mp hβΔ).2 γ hγβ, hαβ, hβδ⟩

/-- **Fodor's pressing-down lemma** on `ω_2^M` inside any transitive `ZFC`-model class `M`:
every internal regressive function on an internal stationary subset `E ⊆ ω_2^M` is constant on an
internal stationary subset of `E`. -/
theorem fodor_omegaTwo_in_model {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {E f : ZFSet.{u}} (hE : IsModelStationaryOmegaTwo M E)
    (hfM : f ∈ M) (hfFunc : ZFSet.IsFunc E M.modelOmegaTwo.toZFSet f)
    (hReg : ∀ ξ ∈ E, ξ ≠ ∅ → ZFSet.zfApp f ξ ∈ ξ) :
    ∃ γ ∈ M.modelOmegaTwo.toZFSet,
      IsModelStationaryOmegaTwo M (E.sep fun ξ ↦ ZFSet.zfApp f ξ = γ) := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hωSpec := hZF.modelOmegaOne_spec
  have hω2Spec := hZF.stInnrModelOrdSucc_spc hωSpec.2.1.1
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  have hFibM : ∀ γ ∈ M.modelOmegaTwo.toZFSet,
      E.sep (fun ξ ↦ ZFSet.zfApp f ξ = γ) ∈ M := by
    intro γ hγ
    have hEq : E.sep (fun ξ ↦ ZFSet.zfApp f ξ = γ) =
        E.sep (fun ξ ↦ ξ ∈ E ∧ ZFSet.zfApp f ξ = γ) := by
      ext ξ; simp only [ZFSet.mem_sep]; tauto
    rw [hEq]
    exact (StDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        refine and_congr_right fun hξE ↦ ⟨fun h ↦ h ▸ isFunc_pair_zfApp_mem hfFunc hξE,
          fun h ↦ zfApp_eq_of_isPartialFunc hfFunc.isPartialFunc h⟩) <|
      (StDef.of_mem_const 0 ⟨E, hE.1⟩).and <|
      (stDef_pairMem_const htr ⟨f, hfM⟩ 1 0).fix ⟨γ, htr.mem_of_mem hω2M hγ⟩).sep_mem
      htr hcomp hE.1
  by_contra hno
  push Not at hno
  let PΩ2 := M.powersetIn M.modelOmegaTwo.toZFSet
  have hPΩ2M : PΩ2 ∈ M := hZF.powersetIn_mem hω2M
  let Rclub := (M.modelOmegaTwo.toZFSet.prod PΩ2).sep fun q ↦
    ∃ γ C : M, q = ZFSet.pair γ.1 C.1 ∧
      (∀ α : M, α.1 ∈ M.modelOmegaTwo.toZFSet → ∃ β : M, β.1 ∈ C.1 ∧ α.1 ∈ β.1) ∧
      (∀ δ : M, δ.1 ∈ M.modelOmegaTwo.toZFSet → δ.1 ≠ ∅ →
        (∀ α : M, α.1 ∈ δ.1 → ∃ β : M, β.1 ∈ C.1 ∧ α.1 ∈ β.1 ∧ β.1 ∈ δ.1) → δ.1 ∈ C.1) ∧
      ∀ ξ : M, ξ.1 ∈ E → ZFSet.pair ξ.1 γ.1 ∈ f → ξ.1 ∉ C.1
  have hRclubM : Rclub ∈ M :=
    (StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Subtype.ext_iff]) <|
      StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
        (StDef.all <| (StDef.of_mem_const 0 ⟨_, hω2M⟩).imp <|
          StDef.ex <| (StDef.of_mem 0 2).and (StDef.of_mem 1 0)).and <|
        (StDef.all <| (StDef.of_mem_const 0 ⟨_, hω2M⟩).imp <|
          ((StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not).imp <|
          (StDef.all <| (StDef.of_mem 0 1).imp <|
            StDef.ex <| (StDef.of_mem 0 3).and <| (StDef.of_mem 1 0).and (StDef.of_mem 0 2)).imp <|
          (StDef.of_mem 0 1)).and <|
        (StDef.all <| (StDef.of_mem_const 0 ⟨E, hE.1⟩).imp <|
          (stDef_pairMem_const htr ⟨f, hfM⟩ 0 2).imp <|
          (StDef.of_mem 0 1).not)).sep_mem htr hcomp (hrud.prod_mem hω2M hPΩ2M)
  obtain ⟨Cfam, hCfamM, hCfamFunc, hCfamRel⟩ := hM.exists_choice_func hω2M hPΩ2M hRclubM
    (fun γ hγ ↦ by
      have hNotStat := hno γ hγ
      unfold IsModelStationaryOmegaTwo at hNotStat
      push Not at hNotStat
      obtain ⟨C, hCClub, hCDisj⟩ := hNotStat (hFibM γ hγ) (Subset.trans ZFSet.sep_subset hE.2.1)
      refine ⟨C, mem_powersetIn_iff.mpr ⟨hCClub.2.1, hCClub.1⟩,
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨hγ, mem_powersetIn_iff.mpr ⟨hCClub.2.1, hCClub.1⟩⟩,
        ⟨γ, htr.mem_of_mem hω2M hγ⟩, ⟨C, hCClub.1⟩, rfl,
        fun α hα ↦ let ⟨β, hβC, hαβ⟩ := hCClub.2.2.1 α.1 hα
          ⟨⟨β, htr.mem_of_mem hCClub.1 hβC⟩, hβC, hαβ⟩,
        fun δ hδ hne hlim ↦ hCClub.2.2.2 δ.1 hδ hne fun α hαδ ↦
          let ⟨β, hβC, hαβ, hβδ⟩ := hlim ⟨α, htr.mem_of_mem δ.2 hαδ⟩ hαδ
          ⟨β.1, hβC, hαβ, hβδ⟩,
        fun ξ hξE hξγ hξC ↦ hCDisj ξ.1
          (ZFSet.mem_sep.mpr ⟨hξE, zfApp_eq_of_isPartialFunc hfFunc.isPartialFunc hξγ⟩) hξC⟩⟩)
  have hCfamClub : ∀ γ ∈ M.modelOmegaTwo.toZFSet,
      IsModelClubOmegaTwo M (ZFSet.zfApp Cfam γ) := by
    intro γ hγ
    have hmem := isFunc_pair_zfApp_mem hCfamFunc hγ
    have hmemSep := hCfamRel γ (ZFSet.zfApp Cfam γ) hmem
    obtain ⟨hpProd, _, _, hpEq, hunb, hcl, _⟩ := ZFSet.mem_sep.mp hmemSep
    obtain ⟨_, hCEq⟩ := ZFSet.pair_injective hpEq
    obtain ⟨hSub, hCM⟩ := mem_powersetIn_iff.mp (ZFSet.pair_mem_prod.mp hpProd).2
    refine ⟨hCM, hSub, fun α hα ↦ ?_, fun δ hδ hne hlim ↦ ?_⟩
    · obtain ⟨β, hβC, hαβ⟩ := hunb ⟨α, htr.mem_of_mem hω2M hα⟩ hα
      exact ⟨β.1, hCEq ▸ hβC, hαβ⟩
    · exact hCEq ▸ hcl ⟨δ, htr.mem_of_mem hω2M hδ⟩ hδ hne fun α hαδ ↦
        let ⟨β, hβC, hαβ, hβδ⟩ := hlim α.1 hαδ
        ⟨⟨β, htr.mem_of_mem hCM hβC⟩, hCEq ▸ hβC, hαβ, hβδ⟩
  let Δ := diagInterOmegaTwo M Cfam
  have hΔClub := isModelClubOmegaTwo_diagInter hM hCfamM hCfamFunc hCfamClub
  let Δ' := Δ \ {∅}
  have hΔ'M : Δ' ∈ M := hrud.sdiff_mem hΔClub.1 (hrud.singleton_mem hrud.empty_mem)
  have hΔ'Club : IsModelClubOmegaTwo M Δ' := by
    refine ⟨hΔ'M, Subset.trans (fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1) hΔClub.2.1,
      fun α hα ↦ ?_, fun δ hδ hne hlim ↦ ?_⟩
    · obtain ⟨β, hβΔ, hαβ⟩ := hΔClub.2.2.1 α hα
      exact ⟨β, ZFSet.mem_sdiff.mpr ⟨hβΔ, fun h0 ↦ ZFSet.notMem_empty α
        (ZFSet.mem_singleton.mp h0 ▸ hαβ)⟩, hαβ⟩
    · exact ZFSet.mem_sdiff.mpr ⟨hΔClub.2.2.2 δ hδ hne fun α hαδ ↦
        let ⟨β, hβΔ', hαβ, hβδ⟩ := hlim α hαδ
        ⟨β, (ZFSet.mem_sdiff.mp hβΔ').1, hαβ, hβδ⟩,
        fun h0 ↦ hne (ZFSet.mem_singleton.mp h0)⟩
  obtain ⟨ξ, hξE, hξΔ'⟩ := hE.2.2 Δ' hΔ'Club
  obtain ⟨hξΔ, hξne0⟩ := ZFSet.mem_sdiff.mp hξΔ'
  have hξne : ξ ≠ ∅ := fun h0 ↦ hξne0 (ZFSet.mem_singleton.mpr h0)
  have hγξ : ZFSet.zfApp f ξ ∈ ξ := hReg ξ hξE hξne
  have hγΩ2 : ZFSet.zfApp f ξ ∈ M.modelOmegaTwo.toZFSet :=
    (ZFSet.isOrdinal_toZFSet M.modelOmegaTwo).isTransitive.mem_trans hγξ (hE.2.1 hξE)
  have hξCγ : ξ ∈ ZFSet.zfApp Cfam (ZFSet.zfApp f ξ) := (ZFSet.mem_sep.mp hξΔ).2 _ hγξ
  have hmem := isFunc_pair_zfApp_mem hCfamFunc hγΩ2
  have hmemSep := hCfamRel (ZFSet.zfApp f ξ) (ZFSet.zfApp Cfam (ZFSet.zfApp f ξ)) hmem
  obtain ⟨_, _, _, hpEq, _, _, hdisj⟩ := ZFSet.mem_sep.mp hmemSep
  obtain ⟨hγEq, hCEq⟩ := ZFSet.pair_injective hpEq
  exact hdisj ⟨ξ, htr.mem_of_mem hE.1 hξE⟩ hξE (hγEq ▸ isFunc_pair_zfApp_mem hfFunc hξE)
    (hCEq ▸ hξCγ)

end InternalDeltaExtraction

end Papers.arxiv_2412_11191

end
