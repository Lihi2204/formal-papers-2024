module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.SimplyLacedSupernovaEnum

/-!
# Corollary 10 and Table 3: Simply-Laced Supernova Enumeration (§4)

This module proves Corollary 10 and Table 3 (`counting.tex:1260–1323`) of Philip Boalch,
*Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

1. **Star-shaped preservation (`isStarShapedTree_supernovaGraphOfEquipped_iff`)**: for any
   realized slope-$2$ simply-laced equipped fission graph $E$, its supernova graph has star-shaped
   tree support if and only if $E$ itself has star-shaped tree support, inducing a bijection on
   non-star isomorphism classes.
2. **Corollary 10 (`corollary10_sigma_one_eq`, `sigma_one_eq_zero`)**:
   $$\sigma(1, n) = \psi(2, n) - N_1(n) + N_2(n) = \psi(2, n) + 1 - \theta(n - 2).$$
3. **Table 3 (`table3_rows_one_to_three`)**: values of $\sigma(k, n)$ for $k \in \{1, 2, 3\}$ and
   $1 \le n \le 10$.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

private theorem isStarShapedTree_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (giso : G₁ ≃g G₂) (h : IsStarShapedTree G₁) :
    IsStarShapedTree G₂ := by
  obtain ⟨htree, c₀, hc₀⟩ := h
  refine ⟨giso.isTree_iff.mp htree, giso c₀, fun w hwc ↦ ?_⟩
  have hce : Nat.card (G₂.neighborSet w) = Nat.card (G₁.neighborSet (giso.symm w)) :=
    Nat.card_congr
      { toFun := fun z ↦ ⟨giso.symm z.1, by
          have hz : G₂.Adj w z.1 := z.2
          exact giso.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hz)⟩
        invFun := fun z ↦ ⟨giso z.1, by
          change G₂.Adj w (giso z.1)
          have hz : G₁.Adj (giso.symm w) z.1 := z.2
          simpa only [RelIso.apply_symm_apply] using giso.map_rel_iff.mpr hz⟩
        left_inv := fun z ↦ Subtype.ext (giso.apply_symm_apply z.1)
        right_inv := fun z ↦ Subtype.ext (giso.symm_apply_apply z.1) }
  rw [hce]
  exact hc₀ _ fun e ↦ hwc (by rw [← e, RelIso.apply_symm_apply])

private theorem supernovaV_ext {E : EquippedFissionGraph}
    {x y : (supernovaGraphOfEquipped E).V} (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) :
    x = y := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk x1) (Fin.ext h2)

private theorem walk_mem_edges_mem_support {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) {e : Sym2 V} (he : e ∈ p.edges) {z : V} (hz : z ∈ e) :
    z ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons a b c _ q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he'
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr q.start_mem_support
    · exact Or.inr (ih he')

/-- For a realized slope-$2$ simply-laced equipped fission graph $E$, its supernova graph has
star-shaped tree support if and only if $E$ itself has star-shaped tree support. -/
theorem isStarShapedTree_supernovaGraphOfEquipped_iff {E : EquippedFissionGraph}
    (hreal : IsRealizedFissionGraph E.toFissionGraph) (hm : E.maxMult = 1) :
    IsStarShapedTree (supernovaGraphOfEquipped E).supportSimpleGraph ↔
      IsStarShapedTree E.supportSimpleGraph := by
  let leg : E.V → ℕ := fun v ↦ (E.weight v : ℕ) - 1
  have ⟨T₀, _, ⟨eT₀⟩⟩ := hreal
  have hneE : Nonempty E.V :=
    ⟨eT₀.equiv.symm (Classical.choice (Nat.card_pos_iff.mp T₀.one_le_numLeaves).1)⟩
  let emb : E.supportSimpleGraph ↪g (supernovaGraphOfEquipped E).supportSimpleGraph :=
    { toFun := fun v ↦ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
      inj' := fun _ _ h ↦ congrArg Sigma.fst h
      map_rel_iff' := fun {a b} ↦ by
        classical
        change (0 < supernovaMult E.toFissionGraph leg ⟨a, ⟨0, _⟩⟩ ⟨b, ⟨0, _⟩⟩) ↔
          0 < E.mult a b
        rw [supernovaMult_def]
        by_cases hab : a = b
        · subst hab; simp [E.loopless]
        · simp [hab] }
  constructor
  · intro hstarS
    by_contra hnonstarE
    obtain ⟨v₀⟩ := hneE
    have hcyc := (isCyclicVertex_supernovaGraphOfCore_iff hreal hm hnonstarE leg
      ⟨v₀, ⟨0, Nat.succ_pos _⟩⟩).mpr rfl
    rcases hcyc with ⟨u, w, hw, _⟩
    exact hstarS.1.isAcyclic w hw
  · intro hstarE
    obtain ⟨v₀⟩ := hneE
    have : Nonempty (supernovaGraphOfEquipped E).V := ⟨⟨v₀, ⟨0, Nat.succ_pos _⟩⟩⟩
    have htreeS : (supernovaGraphOfEquipped E).supportSimpleGraph.IsTree := by
      refine ⟨SimpleGraph.Connected.mk fun x y ↦ ?_, fun u w hw ↦ ?_⟩
      · have hto0 : ∀ z : (supernovaGraphOfEquipped E).V,
            (supernovaGraphOfEquipped E).supportSimpleGraph.Reachable z
              ⟨z.1, ⟨0, Nat.succ_pos _⟩⟩ := by
          rintro ⟨v, ⟨r, hr⟩⟩
          induction r with
          | zero => exact SimpleGraph.Reachable.refl _
          | succ r ih =>
            have hadj : (supernovaGraphOfEquipped E).supportSimpleGraph.Adj
                ⟨v, ⟨r + 1, hr⟩⟩ ⟨v, ⟨r, by omega⟩⟩ := by
              classical
              change 0 < supernovaMult E.toFissionGraph leg _ _
              rw [supernovaMult_def]
              simp only [or_true, ↓reduceIte, Nat.zero_lt_one]
            exact hadj.reachable.trans (ih (by omega))
        obtain ⟨p⟩ := hstarE.1.connected x.1 y.1
        have hcore : ∀ {a b : E.V} (q : E.supportSimpleGraph.Walk a b),
            (supernovaGraphOfEquipped E).supportSimpleGraph.Reachable
              ⟨a, ⟨0, Nat.succ_pos _⟩⟩ ⟨b, ⟨0, Nat.succ_pos _⟩⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a c b hadj q' ih =>
            exact (emb.map_rel_iff.mpr hadj).reachable.trans ih
        exact (hto0 x).trans ((hcore p).trans (hto0 y).symm)
      · classical
        have hex_max_aux : ∀ {l : List ℕ}, l ≠ [] → ∃ M ∈ l, ∀ x ∈ l, x ≤ M := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons a l ih =>
            intro _
            rcases l with _ | ⟨b, l'⟩
            · exact ⟨a, List.mem_singleton.mpr rfl, fun _ hx ↦ by
                rw [List.mem_singleton] at hx; omega⟩
            · obtain ⟨M, hM_mem, hM_max⟩ := ih (List.cons_ne_nil _ _)
              rcases Nat.le_total a M with haM | hMa
              · refine ⟨M, List.mem_cons_of_mem a hM_mem, fun x hx ↦ ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact haM
                · exact hM_max x hx'
              · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact le_rfl
                · exact (hM_max x hx').trans hMa
        have hne_nil : w.support.map (fun z : (supernovaGraphOfEquipped E).V ↦ z.2.val) ≠ [] := by
          have hsup := w.support_ne_nil
          cases h : w.support <;> simp_all
        obtain ⟨M, hM_mem, hM_max⟩ := hex_max_aux hne_nil
        rw [List.mem_map] at hM_mem
        obtain ⟨z₀, hz₀_mem, rfl⟩ := hM_mem
        rcases hz₀_val : z₀.2.val with _ | m₀
        · have hall0 : ∀ z ∈ w.support, z.2.val = 0 := by
            intro z hz
            have hle := hM_max z.2.val (List.mem_map_of_mem hz)
            omega
          have hlift : ∀ {x y : (supernovaGraphOfEquipped E).V}
              (q : (supernovaGraphOfEquipped E).supportSimpleGraph.Walk x y),
              (∀ z ∈ q.support, z.2.val = 0) →
              ∃ qE : E.supportSimpleGraph.Walk x.1 y.1,
                qE.support = q.support.map Sigma.fst ∧
                qE.edges = q.edges.map (Sym2.map Sigma.fst) := by
            intro x y q
            induction q with
            | nil => intro _; exact ⟨.nil, rfl, rfl⟩
            | @cons a b c hadj q' ih =>
              intro hall
              have ha0 : a.2.val = 0 := hall a (by simp)
              have hb0 : b.2.val = 0 := hall b (by simp [SimpleGraph.Walk.start_mem_support])
              have ha_eq : a = emb a.1 := supernovaV_ext rfl ha0
              have hb_eq : b = emb b.1 := supernovaV_ext rfl hb0
              have hadjE : E.supportSimpleGraph.Adj a.1 b.1 :=
                emb.map_rel_iff.mp (ha_eq ▸ hb_eq ▸ hadj)
              obtain ⟨qE', hs', he'⟩ := ih fun z hz ↦ hall z (List.mem_cons_of_mem a hz)
              exact ⟨.cons hadjE qE', by simp [hs'], by simp [he']⟩
          obtain ⟨wE, hsE, heE⟩ := hlift w hall0
          have hwE : wE.IsCycle :=
            { edges_nodup := by
                rw [heE]
                refine hw.edges_nodup.map_on ?_
                intro e₁ he₁ e₂ he₂ heq_e
                rcases e₁ with ⟨a₁, b₁⟩
                rcases e₂ with ⟨a₂, b₂⟩
                change s(a₁.1, b₁.1) = s(a₂.1, b₂.1) at heq_e
                rw [Sym2.eq_iff] at heq_e
                have ha₁ := hall0 a₁ (walk_mem_edges_mem_support w he₁ (Sym2.mem_mk_left a₁ b₁))
                have hb₁ := hall0 b₁ (walk_mem_edges_mem_support w he₁ (Sym2.mem_mk_right a₁ b₁))
                have ha₂ := hall0 a₂ (walk_mem_edges_mem_support w he₂ (Sym2.mem_mk_left a₂ b₂))
                have hb₂ := hall0 b₂ (walk_mem_edges_mem_support w he₂ (Sym2.mem_mk_right a₂ b₂))
                rw [Sym2.eq_iff]
                rcases heq_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨supernovaV_ext h1 (ha₁.trans ha₂.symm),
                    supernovaV_ext h2 (hb₁.trans hb₂.symm)⟩
                · exact Or.inr ⟨supernovaV_ext h1 (ha₁.trans hb₂.symm),
                    supernovaV_ext h2 (hb₁.trans ha₂.symm)⟩
              ne_nil := by
                rintro rfl
                simp only [SimpleGraph.Walk.edges_nil] at heE
                rcases hw_n : w with _ | _
                · exact hw.ne_nil hw_n
                · simp [hw_n] at heE
              support_nodup := by
                rw [hsE, ← List.map_tail]
                refine hw.support_nodup.map_on ?_
                intro a ha b hb heq
                have ha' := hall0 a (List.mem_of_mem_tail ha)
                have hb' := hall0 b (List.mem_of_mem_tail hb)
                exact supernovaV_ext heq (ha'.trans hb'.symm) }
          exact hstarE.1.isAcyclic wE hwE
        · exact not_isCyclicVertex_supernova_leg leg z₀.1 z₀.2 (by omega) ⟨u, w, hw, hz₀_mem⟩
    refine ⟨htreeS, ?_⟩
    obtain ⟨T, hsT, ⟨eT⟩⟩ := hreal
    have hmT : (fissionGraphOfTree T).maxMult = 1 := eT.maxMult_eq.symm.trans hm
    have hsT2 : T.slope = 2 := by
      have := maxMult_fissionGraphOfTree_eq hsT
      omega
    have hstarT : IsStarShapedTree (fissionGraphOfTree T).supportSimpleGraph :=
      isStarShapedTree_of_iso
        { toEquiv := eT.equiv
          map_rel_iff' := fun {a b} ↦ by
            change 0 < (fissionGraphOfTree T).mult (eT.equiv a) (eT.equiv b) ↔ 0 < E.mult a b
            rw [eT.mult_comm] } hstarE
    have hcond := (isStarShapedTree_support_fissionGraphOfTree_iff hsT2).mp hstarT
    classical
    let _ := T.finiteJ 1
    let _ := T.finiteJ 2
    let _ := Fintype.ofFinite (T.J 1)
    let _ := Fintype.ofFinite (T.J 2)
    obtain ⟨hc2, y₁, hy₁⟩ := hcond
    have hcomp : Nat.card {y : T.J 2 // y ≠ y₁} = 1 := by
      have hsum : Nat.card {y : T.J 2 // y = y₁} + Nat.card {y : T.J 2 // y ≠ y₁} =
          Nat.card (T.J 2) := by
        rw [← Nat.card_sum]
        exact Nat.card_congr (Equiv.sumCompl (fun y : T.J 2 ↦ y = y₁))
      have h1 : Nat.card {y : T.J 2 // y = y₁} = 1 := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_unique
      omega
    obtain ⟨hsub_y₂, ⟨⟨y₂, hy21⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp hcomp
    obtain ⟨hsub_x₁, ⟨⟨x₁, hx₁⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp hy₁
    have hadjT : ∀ a b : T.J 1,
        (fissionGraphOfTree T).supportSimpleGraph.Adj a b ↔ T.π 1 a ≠ T.π 1 b := by
      intro a b
      change 0 < treeEdgeMult T a b ↔ T.π 1 a ≠ T.π 1 b
      by_cases hab : a = b
      · subst hab; rw [treeEdgeMult_self]; simp
      · have hle3 : branchHeight T a b ≤ 3 := by
          have h := branchHeight_le_slope_succ T a b; omega
        have h2 := two_le_branchHeight T hab
        rw [treeEdgeMult_of_ne T hab]
        constructor
        · intro hpos heq
          have hle2 : branchHeight T a b ≤ 2 :=
            (branchHeight_le_iff T a b 2 (by omega)).mpr (by exact heq)
          omega
        · intro hne
          have hnot2 : ¬ branchHeight T a b ≤ 2 := by
            rw [branchHeight_le_iff T a b 2 (by omega)]
            exact hne
          omega
    have hdeg_T : ∀ w : T.J 1, w ≠ x₁ →
        Nat.card ((fissionGraphOfTree T).supportSimpleGraph.neighborSet w) ≤ 1 := by
      intro w hw1
      have hwy2 : T.π 1 w = y₂ := by
        by_contra hne
        have : T.π 1 w = y₁ := by
          by_contra hne1
          exact hne (congrArg Subtype.val (hsub_y₂.elim ⟨T.π 1 w, hne1⟩ ⟨y₂, hy21⟩))
        exact hw1 (congrArg Subtype.val (hsub_x₁.elim ⟨w, this⟩ ⟨x₁, hx₁⟩))
      have hinj : Function.Injective
          (fun nbr : (fissionGraphOfTree T).supportSimpleGraph.neighborSet w ↦ ()) := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ _
        apply Subtype.ext
        have ha1 : T.π 1 a = y₁ := by
          by_contra hne1
          have ha2 : T.π 1 a = y₂ :=
            congrArg Subtype.val (hsub_y₂.elim ⟨T.π 1 a, hne1⟩ ⟨y₂, hy21⟩)
          exact (hadjT w a).mp ha (hwy2.trans ha2.symm)
        have hb1 : T.π 1 b = y₁ := by
          by_contra hne1
          have hb2 : T.π 1 b = y₂ :=
            congrArg Subtype.val (hsub_y₂.elim ⟨T.π 1 b, hne1⟩ ⟨y₂, hy21⟩)
          exact (hadjT w b).mp hb (hwy2.trans hb2.symm)
        exact (congrArg Subtype.val (hsub_x₁.elim ⟨a, ha1⟩ ⟨x₁, hx₁⟩)).trans
          (congrArg Subtype.val (hsub_x₁.elim ⟨b, hb1⟩ ⟨x₁, hx₁⟩)).symm
      exact (Nat.card_le_card_of_injective _ hinj).trans (by rw [Nat.card_unique])
    let c₀ : E.V := eT.equiv.symm x₁
    refine ⟨⟨c₀, ⟨0, Nat.succ_pos _⟩⟩, ?_⟩
    rintro ⟨zv, ⟨zr, hzr⟩⟩ hzc
    rcases zr with _ | m
    · have hv_ne : zv ≠ c₀ := by
        intro hv
        apply hzc
        subst hv
        rfl
      have hx_ne : eT.equiv zv ≠ x₁ := by
        intro hxe
        apply hv_ne
        exact eT.equiv.injective (hxe.trans (eT.equiv.apply_symm_apply x₁).symm)
      have hcard_x : Nat.card (E.supportSimpleGraph.neighborSet zv) =
          Nat.card ((fissionGraphOfTree T).supportSimpleGraph.neighborSet (eT.equiv zv)) :=
        Nat.card_congr
          { toFun := fun w ↦ ⟨eT.equiv w.1, by
              change 0 < (fissionGraphOfTree T).mult (eT.equiv zv) (eT.equiv w.1)
              rw [eT.mult_comm]; exact w.2⟩
            invFun := fun w ↦ ⟨eT.equiv.symm w.1, by
              have h := w.2
              change 0 < (fissionGraphOfTree T).mult (eT.equiv zv) w.1 at h
              rw [← eT.equiv.apply_symm_apply w.1, eT.mult_comm] at h
              exact h⟩
            left_inv := fun w ↦ Subtype.ext (eT.equiv.symm_apply_apply w.1)
            right_inv := fun w ↦ Subtype.ext (eT.equiv.apply_symm_apply w.1) }
      have hdeg1 : Nat.card (E.supportSimpleGraph.neighborSet zv) ≤ 1 := by
        rw [hcard_x]
        exact hdeg_T (eT.equiv zv) hx_ne
      let f : (supernovaGraphOfEquipped E).supportSimpleGraph.neighborSet ⟨zv, ⟨0, hzr⟩⟩ →
          Option (E.supportSimpleGraph.neighborSet zv) := fun w ↦
        if h0 : w.1.2.val = 0 then
          some ⟨w.1.1, by
            have hw_eq : w.1 = emb w.1.1 := supernovaV_ext rfl h0
            have hadj : (supernovaGraphOfEquipped E).supportSimpleGraph.Adj
                (emb zv) w.1 := w.2
            rw [hw_eq] at hadj
            exact emb.map_rel_iff.mp hadj⟩
        else none
      have hleg1 : ∀ q : (supernovaGraphOfEquipped E).V,
          (supernovaGraphOfEquipped E).supportSimpleGraph.Adj ⟨zv, ⟨0, hzr⟩⟩ q →
          q.2.val ≠ 0 → q.1 = zv ∧ q.2.val = 1 := by
        intro q hadj hq0
        have hm_pos : 0 < supernovaMult E.toFissionGraph leg ⟨zv, ⟨0, hzr⟩⟩ q := hadj
        rw [supernovaMult_def] at hm_pos
        dsimp only at hm_pos
        by_cases h1 : zv = q.1
        · simp only [h1, ↓reduceIte] at hm_pos
          by_cases h2 : 1 = q.2.val
          · exact ⟨h1.symm, h2.symm⟩
          · have hnot : ¬ (0 + 1 = q.2.val ∨ q.2.val + 1 = 0) := by omega
            simp only [hnot, ↓reduceIte] at hm_pos
            omega
        · simp only [h1, true_and, hq0, ↓reduceIte] at hm_pos
          omega
      have hinj : Function.Injective f := by
        intro a b heq
        by_cases ha0 : a.1.2.val = 0 <;> by_cases hb0 : b.1.2.val = 0 <;>
          simp only [f, ha0, hb0, ↓reduceDIte] at heq
        · apply Subtype.ext
          have h1 : a.1.1 = b.1.1 :=
            congrArg (Subtype.val : E.supportSimpleGraph.neighborSet zv → E.V)
              (Option.some.inj heq)
          exact supernovaV_ext h1 (ha0.trans hb0.symm)
        · nomatch heq
        · nomatch heq
        · apply Subtype.ext
          obtain ⟨ha1, ha2⟩ := hleg1 a.1 a.2 ha0
          obtain ⟨hb1, hb2⟩ := hleg1 b.1 b.2 hb0
          exact supernovaV_ext (ha1.trans hb1.symm) (ha2.trans hb2.symm)
      have hle := Nat.card_le_card_of_injective f hinj
      refine hle.trans ?_
      let _ := Fintype.ofFinite (E.supportSimpleGraph.neighborSet zv)
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
      omega
    · set z : (supernovaGraphOfEquipped E).V := ⟨zv, ⟨m + 1, hzr⟩⟩
      have hleg_m : ∀ q : (supernovaGraphOfEquipped E).V,
          (supernovaGraphOfEquipped E).supportSimpleGraph.Adj z q →
          q.1 = zv ∧ (m + 1 + 1 = q.2.val ∨ q.2.val + 1 = m + 1) := by
        intro q hadj
        have hm_pos : 0 < supernovaMult E.toFissionGraph leg z q := hadj
        rw [supernovaMult_def] at hm_pos
        dsimp only [z] at hm_pos
        by_cases h1 : zv = q.1
        · simp only [h1, ↓reduceIte] at hm_pos
          split_ifs at hm_pos with h2
          · exact ⟨h1.symm, h2⟩
          · omega
        · simp only [h1, Nat.succ_ne_zero, false_and, ↓reduceIte] at hm_pos
          omega
      let f : (supernovaGraphOfEquipped E).supportSimpleGraph.neighborSet z → Bool :=
        fun w ↦ decide (w.1.2.val = m)
      have hinj : Function.Injective f := by
        intro a b heq
        apply Subtype.ext
        obtain ⟨ha1, ha_s⟩ := hleg_m a.1 a.2
        obtain ⟨hb1, hb_s⟩ := hleg_m b.1 b.2
        have hbool : decide (a.1.2.val = m) = decide (b.1.2.val = m) := heq
        refine supernovaV_ext (ha1.trans hb1.symm) ?_
        by_cases ham : a.1.2.val = m
        · have hbm : b.1.2.val = m := of_decide_eq_true (by simpa [ham] using hbool.symm)
          omega
        · rw [decide_eq_false ham] at hbool
          have hbm : b.1.2.val ≠ m := of_decide_eq_false hbool.symm
          omega
      exact (Nat.card_le_card_of_injective f hinj).trans
        (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

/-! ### Corollary 10 and Tables 3–4 (`counting.tex:1286–1372`) -/

private noncomputable def nonStarRealizedEquippedClassEquivNonStarSupernovaClass (n : ℕ) :
    {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = 1 ∧
      ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c ∧
        IsRealizedFissionGraph E.toFissionGraph ∧ ¬ IsStarShapedTree E.supportSimpleGraph} ≃
    {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
      ∃ S : FissionGraph, FissionGraphClass.of S = c ∧
        IsSupernovaGraph S ∧ ¬ IsStarShapedTree S.supportSimpleGraph} where
  toFun c :=
    ⟨equippedClassToSupernovaClass c.1, by
      obtain ⟨E, hE, hreal, hnonstar⟩ := c.2.2.2
      have hr : E.rank = n := by
        rw [← EquippedFissionGraphClass.rank_of, hE]; exact c.2.1
      have hm : E.maxMult = 1 := by
        rw [← EquippedFissionGraphClass.maxMult_of, hE]; exact c.2.2.1
      rw [← hE, equippedClassToSupernovaClass_of]
      refine ⟨?_, ?_, supernovaGraphOfEquipped E, rfl,
        ⟨E.toFissionGraph, fun i ↦ (E.weight i : ℕ) - 1, hreal, ⟨FissionGraph.Iso.refl _⟩⟩,
        fun hstar ↦ hnonstar ((isStarShapedTree_supernovaGraphOfEquipped_iff hreal hm).mp hstar)⟩
      · rw [FissionGraphClass.numVertices_of, card_supernovaGraphOfEquipped_V]; exact hr
      · rw [FissionGraphClass.maxMult_of]
        have hmax := maxMult_supernovaGraphOfCore_of_one_le E.toFissionGraph
          (fun i ↦ (E.weight i : ℕ) - 1) (by omega)
        change (supernovaGraphOfCore E.toFissionGraph (fun i ↦ (E.weight i : ℕ) - 1)).maxMult = 1
        rw [hmax, hm]⟩
  invFun c :=
    let hp : ∃ S : FissionGraph, FissionGraphClass.of S = c.1 ∧ IsSupernovaGraph S :=
      let ⟨S, hS, hsup, _⟩ := c.2.2.2; ⟨S, hS, hsup⟩
    ⟨EquippedFissionGraphClass.of (equippedOfSupernovaWitness hp), by
      have hG : FissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
      have hreal : IsRealizedFissionGraph hp.choose_spec.2.choose :=
        hp.choose_spec.2.choose_spec.choose_spec.1
      obtain ⟨e⟩ := hp.choose_spec.2.choose_spec.choose_spec.2
      have hGS : FissionGraphClass.of (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp)) =
          c.1 := by
        rw [supernovaGraphOfEquipped_witness hp]
        exact (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG
      have h1 : 1 ≤ (equippedOfSupernovaWitness hp).maxMult := by
        obtain ⟨T, hsT, ⟨eT⟩⟩ := hreal
        have hmT := maxMult_fissionGraphOfTree_eq hsT
        have heq := eT.maxMult_eq
        rw [show (equippedOfSupernovaWitness hp).maxMult = hp.choose_spec.2.choose.maxMult from rfl,
          heq, hmT]
        omega
      have hmax := maxMult_supernovaGraphOfCore_of_one_le
        (equippedOfSupernovaWitness hp).toFissionGraph
        (fun i ↦ ((equippedOfSupernovaWitness hp).weight i : ℕ) - 1) h1
      have hGm : (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp)).maxMult = 1 := by
        have h2 := FissionGraphClass.maxMult_of
          (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp))
        rw [hGS] at h2
        exact h2.symm.trans c.2.2.1
      have hmE : (equippedOfSupernovaWitness hp).maxMult = 1 := by
        change (supernovaGraphOfCore (equippedOfSupernovaWitness hp).toFissionGraph
          (fun i ↦ ((equippedOfSupernovaWitness hp).weight i : ℕ) - 1)).maxMult = 1 at hGm
        rw [hmax] at hGm
        exact hGm
      have hGn : Nat.card (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp)).V = n := by
        have h2 := FissionGraphClass.numVertices_of
          (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp))
        rw [hGS] at h2
        exact h2.symm.trans c.2.1
      rw [card_supernovaGraphOfEquipped_V] at hGn
      refine ⟨?_, ?_, equippedOfSupernovaWitness hp, rfl, hreal, fun hstar ↦ ?_⟩
      · rw [EquippedFissionGraphClass.rank_of]; exact hGn
      · rw [EquippedFissionGraphClass.maxMult_of]; exact hmE
      · have hstarS := (isStarShapedTree_supernovaGraphOfEquipped_iff hreal hmE).mpr hstar
        obtain ⟨S₀, hS₀, _, hnonstar₀⟩ := c.2.2.2
        obtain ⟨eS⟩ := FissionGraphClass.of_eq_iff.mp (hGS.trans hS₀.symm)
        exact hnonstar₀ (isStarShapedTree_of_iso
          { toEquiv := eS.equiv
            map_rel_iff' := fun {a b} ↦ by
              change 0 < S₀.mult (eS.equiv a) (eS.equiv b) ↔
                0 < (supernovaGraphOfEquipped (equippedOfSupernovaWitness hp)).mult a b
              rw [eS.mult_comm] } hstarS)⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    obtain ⟨E₁, hE₁, hreal₁, hnonstar₁⟩ := c.2.2.2
    have hm₁ : E₁.maxMult = 1 := by
      rw [← EquippedFissionGraphClass.maxMult_of, hE₁]; exact c.2.2.1
    have hhex : ∃ G : FissionGraph,
        FissionGraphClass.of G = equippedClassToSupernovaClass c.1 ∧ IsSupernovaGraph G :=
      ⟨supernovaGraphOfEquipped E₁, by rw [← hE₁, equippedClassToSupernovaClass_of],
        E₁.toFissionGraph, fun i ↦ (E₁.weight i : ℕ) - 1, hreal₁, ⟨FissionGraph.Iso.refl _⟩⟩
    have hG : FissionGraphClass.of hhex.choose = equippedClassToSupernovaClass c.1 :=
      hhex.choose_spec.1
    have hreal₂ : IsRealizedFissionGraph (equippedOfSupernovaWitness hhex).toFissionGraph :=
      hhex.choose_spec.2.choose_spec.choose_spec.1
    obtain ⟨e⟩ := hhex.choose_spec.2.choose_spec.choose_spec.2
    have hGS : FissionGraphClass.of (supernovaGraphOfEquipped E₁) =
        FissionGraphClass.of (supernovaGraphOfEquipped (equippedOfSupernovaWitness hhex)) := by
      rw [supernovaGraphOfEquipped_witness hhex]
      have hG' : FissionGraphClass.of (supernovaGraphOfEquipped E₁) =
          FissionGraphClass.of hhex.choose :=
        (by rw [← hE₁, equippedClassToSupernovaClass_of] :
          FissionGraphClass.of (supernovaGraphOfEquipped E₁) =
            equippedClassToSupernovaClass c.1).trans hG.symm
      exact hG'.trans (FissionGraphClass.of_eq_iff.mpr ⟨e⟩)
    obtain ⟨eS⟩ := FissionGraphClass.of_eq_iff.mp hGS
    have h1 : 1 ≤ (equippedOfSupernovaWitness hhex).maxMult := by
      obtain ⟨T, hsT, ⟨eT⟩⟩ := hreal₂
      have hmT := maxMult_fissionGraphOfTree_eq hsT
      have heq := eT.maxMult_eq
      rw [heq, hmT]
      omega
    have hm₂ : (equippedOfSupernovaWitness hhex).maxMult = 1 := by
      have hmax := maxMult_supernovaGraphOfCore_of_one_le
        (equippedOfSupernovaWitness hhex).toFissionGraph
        (fun i ↦ ((equippedOfSupernovaWitness hhex).weight i : ℕ) - 1) h1
      have hGm := eS.maxMult_eq
      have hmax₁ := maxMult_supernovaGraphOfCore_of_one_le E₁.toFissionGraph
        (fun i ↦ (E₁.weight i : ℕ) - 1) (by omega)
      change (supernovaGraphOfCore E₁.toFissionGraph (fun i ↦ (E₁.weight i : ℕ) - 1)).maxMult =
        (supernovaGraphOfCore (equippedOfSupernovaWitness hhex).toFissionGraph
          (fun i ↦ ((equippedOfSupernovaWitness hhex).weight i : ℕ) - 1)).maxMult at hGm
      rw [hmax₁, hmax, hm₁] at hGm
      exact hGm.symm
    have hnonstar₂ : ¬ IsStarShapedTree (equippedOfSupernovaWitness hhex).supportSimpleGraph := by
      intro hstar₂
      have hstarS₂ := (isStarShapedTree_supernovaGraphOfEquipped_iff hreal₂ hm₂).mpr hstar₂
      have hstarS₁ : IsStarShapedTree (supernovaGraphOfEquipped E₁).supportSimpleGraph :=
        isStarShapedTree_of_iso
          { toEquiv := eS.equiv.symm
            map_rel_iff' := fun {a b} ↦ by
              have h := eS.mult_comm (eS.equiv.symm a) (eS.equiv.symm b)
              simp only [Equiv.apply_symm_apply] at h
              change 0 < supernovaMult E₁.toFissionGraph (fun i ↦ (E₁.weight i : ℕ) - 1)
                (eS.equiv.symm a) (eS.equiv.symm b) ↔
                0 < supernovaMult (equippedOfSupernovaWitness hhex).toFissionGraph
                  (fun i ↦ ((equippedOfSupernovaWitness hhex).weight i : ℕ) - 1) a b
              rw [h] } hstarS₂
      exact hnonstar₁ ((isStarShapedTree_supernovaGraphOfEquipped_iff hreal₁ hm₁).mp hstarS₁)
    obtain ⟨eC, hw⟩ := equippedIso_of_nonStar_supernovaIso hreal₁ hreal₂ hm₁ hm₂
      hnonstar₁ hnonstar₂ eS
    let eE : EquippedFissionGraph.Iso E₁ (equippedOfSupernovaWitness hhex) :=
      { toIso := eC, weight_comm := hw }
    exact (EquippedFissionGraphClass.of_eq_iff.mpr ⟨eE.symm⟩).trans hE₁
  right_inv c := by
    apply Subtype.ext
    dsimp only
    let hp : ∃ S : FissionGraph, FissionGraphClass.of S = c.1 ∧ IsSupernovaGraph S :=
      let ⟨S, hS, hsup, _⟩ := c.2.2.2; ⟨S, hS, hsup⟩
    have hG : FissionGraphClass.of hp.choose = c.1 := hp.choose_spec.1
    obtain ⟨e⟩ := hp.choose_spec.2.choose_spec.choose_spec.2
    rw [equippedClassToSupernovaClass_of, supernovaGraphOfEquipped_witness hp]
    exact (FissionGraphClass.of_eq_iff.mpr ⟨e.symm⟩).trans hG

/-- **Corollary 10 (`counting.tex:1286–1294`)**: for every $n \ge 2$, the number $\sigma(1, n)$ of
isomorphism classes of simply-laced supernova graphs with $n$ nodes satisfies
$$\sigma(1, n) = \psi(2, n) - N_1(n) + N_2(n) = \psi(2, n) + 1 - \theta(n - 2).$$ -/
theorem corollary10_sigma_one_eq {n : ℕ} (hn : 2 ≤ n) :
    sigma 1 n = psi 2 n + 1 - theta (n - 2) := by
  classical
  let AllE := {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = 1 ∧
    ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c ∧
      IsRealizedFissionGraph E.toFissionGraph}
  let StarE := {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = 1 ∧
    ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c ∧
      IsRealizedFissionGraph E.toFissionGraph ∧ IsStarShapedTree E.supportSimpleGraph}
  let NonStarE := {c : EquippedFissionGraphClass // c.rank = n ∧ c.maxMult = 1 ∧
    ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c ∧
      IsRealizedFissionGraph E.toFissionGraph ∧ ¬ IsStarShapedTree E.supportSimpleGraph}
  let AllS := {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
    ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S}
  let StarS := {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
    ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S ∧
      IsStarShapedTree S.supportSimpleGraph}
  let NonStarS := {c : FissionGraphClass // c.numVertices = n ∧ c.maxMult = 1 ∧
    ∃ S : FissionGraph, FissionGraphClass.of S = c ∧ IsSupernovaGraph S ∧
      ¬ IsStarShapedTree S.supportSimpleGraph}
  have hp_gt : 1 + (n - 1) / 2 ≤ Fintype.card (n - 1).Partition := by
    have h2 := card_partition_two_le_parts (by omega : 1 ≤ n - 1)
    have hle : Nat.card {P : (n - 1).Partition // P.parts.card = 2} ≤
        Nat.card {P : (n - 1).Partition // 2 ≤ P.parts.card} :=
      Nat.card_le_card_of_injective (fun p ↦ ⟨p.1, p.2.ge⟩)
        fun _ _ h ↦ Subtype.ext (by injection h)
    rw [card_partition_parts_eq_two, h2] at hle
    have hpos : 1 ≤ Fintype.card (n - 1).Partition :=
      Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete (n - 1)⟩
    omega
  have h9 := lemma9_N2_star_shaped_count hn
  have hN2 : Nat.card StarS = N2 n := rfl
  have : Finite {c : FissionTreeClass // c.slope ≤ 3 ∧ c.numLeaves = n} :=
    instFiniteFissionTreeSlopeLeGraded 3 ⟨n, by omega⟩
  have : Finite {c : FissionTreeClass // c.slope = 3 ∧ c.numLeaves = n} :=
    Finite.of_injective
      (fun c : {c : FissionTreeClass // c.slope = 3 ∧ c.numLeaves = n} ↦
        (⟨c.1, c.2.1.le, c.2.2⟩ : {c : FissionTreeClass // c.slope ≤ 3 ∧ c.numLeaves = n}))
      fun _ _ h ↦ Subtype.ext (by injection h)
  have : Finite {c : WeightedFissionTreeClass // c.slope = 2 ∧ c.rank = n} :=
    Finite.of_equiv _ (fissionTreeSlopeSuccEquivWeightedFissionTree (k := 2) (by omega) n)
  have : Finite AllE :=
    Finite.of_equiv _ (weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass le_rfl n)
  have : Finite StarE :=
    Finite.of_injective
      (fun s : StarE ↦ (⟨s.1, s.2.1, s.2.2.1,
        let ⟨E, hE, hreal, _⟩ := s.2.2.2; ⟨E, hE, hreal⟩⟩ : AllE))
      fun _ _ h ↦ Subtype.ext (by injection h)
  have : Finite NonStarE :=
    Finite.of_injective
      (fun s : NonStarE ↦ (⟨s.1, s.2.1, s.2.2.1,
        let ⟨E, hE, hreal, _⟩ := s.2.2.2; ⟨E, hE, hreal⟩⟩ : AllE))
      fun _ _ h ↦ Subtype.ext (by injection h)
  have : Finite StarS := Nat.finite_of_card_ne_zero (by omega)
  have : Finite NonStarS :=
    Finite.of_equiv _ (nonStarRealizedEquippedClassEquivNonStarSupernovaClass n)
  have hsplitE : Nat.card StarE + Nat.card NonStarE = Nat.card AllE := by
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun x ↦ match x with
          | Sum.inl s => ⟨s.1, s.2.1, s.2.2.1, let ⟨E, hE, hr, _⟩ := s.2.2.2; ⟨E, hE, hr⟩⟩
          | Sum.inr s => ⟨s.1, s.2.1, s.2.2.1, let ⟨E, hE, hr, _⟩ := s.2.2.2; ⟨E, hE, hr⟩⟩
        invFun := fun c ↦
          if h : ∃ E : EquippedFissionGraph, EquippedFissionGraphClass.of E = c.1 ∧
              IsRealizedFissionGraph E.toFissionGraph ∧ IsStarShapedTree E.supportSimpleGraph then
            Sum.inl ⟨c.1, c.2.1, c.2.2.1, h⟩
          else
            Sum.inr ⟨c.1, c.2.1, c.2.2.1, by
              obtain ⟨E, hE, hreal⟩ := c.2.2.2
              exact ⟨E, hE, hreal, fun hstar ↦ h ⟨E, hE, hreal, hstar⟩⟩⟩
        left_inv := fun x ↦ by
          rcases x with s | s
          · dsimp only
            simp only [s.2.2.2, ↓reduceDIte]
            rfl
          · dsimp only
            have hnot : ¬ ∃ E' : EquippedFissionGraph, EquippedFissionGraphClass.of E' = s.1 ∧
                IsRealizedFissionGraph E'.toFissionGraph ∧
                IsStarShapedTree E'.supportSimpleGraph := by
              rintro ⟨E', hE', _, hstar'⟩
              obtain ⟨E, hE, _, hnonstar⟩ := s.2.2.2
              obtain ⟨eE⟩ := EquippedFissionGraphClass.of_eq_iff.mp (hE'.trans hE.symm)
              exact hnonstar (isStarShapedTree_of_iso
                { toEquiv := eE.equiv
                  map_rel_iff' := fun {a b} ↦ by
                    change 0 < E.mult (eE.equiv a) (eE.equiv b) ↔ 0 < E'.mult a b
                    rw [eE.mult_comm] } hstar')
            simp only [hnot, ↓reduceDIte]
            rfl
        right_inv := fun c ↦ by
          dsimp only
          split_ifs <;> rfl }
  have hsplitS : Nat.card StarS + Nat.card NonStarS = Nat.card AllS := by
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := fun x ↦ match x with
          | Sum.inl s => ⟨s.1, s.2.1, s.2.2.1, let ⟨S, hS, hs, _⟩ := s.2.2.2; ⟨S, hS, hs⟩⟩
          | Sum.inr s => ⟨s.1, s.2.1, s.2.2.1, let ⟨S, hS, hs, _⟩ := s.2.2.2; ⟨S, hS, hs⟩⟩
        invFun := fun c ↦
          if h : ∃ S : FissionGraph, FissionGraphClass.of S = c.1 ∧
              IsSupernovaGraph S ∧ IsStarShapedTree S.supportSimpleGraph then
            Sum.inl ⟨c.1, c.2.1, c.2.2.1, h⟩
          else
            Sum.inr ⟨c.1, c.2.1, c.2.2.1, by
              obtain ⟨S, hS, hsup⟩ := c.2.2.2
              exact ⟨S, hS, hsup, fun hstar ↦ h ⟨S, hS, hsup, hstar⟩⟩⟩
        left_inv := fun x ↦ by
          rcases x with s | s
          · dsimp only
            simp only [s.2.2.2, ↓reduceDIte]
            rfl
          · dsimp only
            have hnot : ¬ ∃ S' : FissionGraph, FissionGraphClass.of S' = s.1 ∧
                IsSupernovaGraph S' ∧ IsStarShapedTree S'.supportSimpleGraph := by
              rintro ⟨S', hS', _, hstar'⟩
              obtain ⟨S, hS, _, hnonstar⟩ := s.2.2.2
              obtain ⟨eS⟩ := FissionGraphClass.of_eq_iff.mp (hS'.trans hS.symm)
              exact hnonstar (isStarShapedTree_of_iso
                { toEquiv := eS.equiv
                  map_rel_iff' := fun {a b} ↦ by
                    change 0 < S.mult (eS.equiv a) (eS.equiv b) ↔ 0 < S'.mult a b
                    rw [eS.mult_comm] } hstar')
            simp only [hnot, ↓reduceDIte]
            rfl
        right_inv := fun c ↦ by
          dsimp only
          split_ifs <;> rfl }
  have hpsi : Nat.card AllE = psi 2 n := by
    rw [psi_def]
    exact Nat.card_congr
      (weightedFissionTreeClassEquivRealizedEquippedFissionGraphClass le_rfl n).symm
  have hsigma : Nat.card AllS = sigma 1 n := rfl
  have hN1 : Nat.card StarE = N1 n := rfl
  have hN2 : Nat.card StarS = N2 n := rfl
  have hnonstar_eq : Nat.card NonStarE = Nat.card NonStarS :=
    Nat.card_congr (nonStarRealizedEquippedClassEquivNonStarSupernovaClass n)
  have h8 := (lemma8_N1_formula hn).2
  have h9 := lemma9_N2_star_shaped_count hn
  have htheta_succ : theta (n - 1) = theta (n - 2) + Fintype.card (n - 1).Partition := by
    have heq : n - 2 + 1 = n - 1 := by omega
    rw [← heq, theta_succ]
  have hp_ge : (n - 1) / 2 ≤ Fintype.card (n - 1).Partition := by
    rw [← card_partition_parts_eq_two (n - 1), ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have htheta_ge : n ≤ theta (n - 1) := by
    rw [theta_eq_two_add_sum (by omega : 1 ≤ n - 1)]
    have hcard_icc : (Finset.Icc 2 (n - 1)).card = n - 2 := by rw [Nat.card_Icc]; omega
    have hsum_ge : n - 2 ≤ ∑ m ∈ Finset.Icc 2 (n - 1), Fintype.card m.Partition := by
      calc n - 2 = ∑ _ ∈ Finset.Icc 2 (n - 1), 1 := by
            rw [Finset.sum_const, hcard_icc, smul_eq_mul, mul_one]
        _ ≤ ∑ m ∈ Finset.Icc 2 (n - 1), Fintype.card m.Partition :=
          Finset.sum_le_sum fun m _ ↦ Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete m⟩
    omega
  omega

/-- For every $k \ge 1$, there are no supernova graphs with $1$ node and maximum edge
multiplicity $k$, i.e., $\sigma(k, 1) = 0$ (`counting.tex:1305–1307`). -/
theorem sigma_one_eq_zero {k : ℕ} (hk : 1 ≤ k) : sigma k 1 = 0 := by
  rw [sigma_def, Nat.card_eq_zero]
  left
  refine ⟨fun c ↦ ?_⟩
  obtain ⟨S, hS, _⟩ := c.2.2.2
  have hV : Nat.card S.V = 1 := by
    rw [← FissionGraphClass.numVertices_of, hS]; exact c.2.1
  have hm : S.maxMult = k := by
    rw [← FissionGraphClass.maxMult_of, hS]; exact c.2.2.1
  have hsub : Subsingleton S.V := (Nat.card_eq_one_iff_unique.mp hV).1
  have hm0 : S.maxMult = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    rw [S.maxMult_le_iff]
    intro u v
    rw [Subsingleton.elim u v, S.loopless]
  omega

/-- **Table 3 (`counting.tex:1299–1320`)**: exact values of $\sigma(k, n)$ for $k \in \{1, 2, 3\}$
and $1 \le n \le 10$. -/
theorem table3_rows_one_to_three :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (sigma 1) =
      [0, 1, 2, 6, 14, 36, 78, 172, 350, 709]) ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (sigma 2) =
      [0, 1, 4, 16, 48, 148, 407, 1121, 2933, 7612]) ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (sigma 3) =
      [0, 1, 5, 25, 95, 365, 1271, 4383, 14479, 47198]) := by
  have h1_one : sigma 1 1 = 0 := sigma_one_eq_zero le_rfl
  have h2_one : sigma 2 1 = 0 := sigma_one_eq_zero (by omega)
  have h3_one : sigma 3 1 = 0 := sigma_one_eq_zero (by omega)
  have h1_ge2 : ∀ n : ℕ, 2 ≤ n →
      sigma 1 n = phiTable 3 n + 1 -
        ∑ i ∈ Finset.range (n - 2 + 1), if i = 0 then 1 else PhiTable 2 i := by
    intro n hn
    rw [corollary10_sigma_one_eq hn, psi_eq_phi_succ (by omega : 1 ≤ 2) n,
      phi_eq_phiTable 3 n, theta_eq_sum_PhiTable (n - 2)]
  have h2_any : ∀ n : ℕ, sigma 2 n = phiTable 4 n := by
    intro n
    rw [(proposition7_sigma_eq le_rfl n).2, phi_eq_phiTable 4 n]
  have h3_any : ∀ n : ℕ, sigma 3 n = phiTable 5 n := by
    intro n
    rw [(proposition7_sigma_eq (by omega : 2 ≤ 3) n).2, phi_eq_phiTable 5 n]
  simp only [List.map_cons, List.map_nil, h1_one, h2_one, h3_one,
    h1_ge2 2 (by omega), h1_ge2 3 (by omega), h1_ge2 4 (by omega), h1_ge2 5 (by omega),
    h1_ge2 6 (by omega), h1_ge2 7 (by omega), h1_ge2 8 (by omega), h1_ge2 9 (by omega),
    h1_ge2 10 (by omega), h2_any, h3_any]
  refine ⟨?_, ?_, ?_⟩ <;> decide


end Papers.arxiv_2410_23358
