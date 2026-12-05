module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.ChordSimpleProps

/-!
# Real-Interval Walk Lemmas and Proposition 4.3 Base Case

Defines the non-special node set `cjSet` on a real open interval `J` and proves real-interval
walk lemmas together with the base case `prop43_base_case` (`(cjSet J).card = 0`) of Proposition
4.3 (`arXiv:2409.01651v1`, Section 4), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_01651.exists_special_p_and_q`: every combinatorial real dessin contains at
  least two special vertices (at least one labeled `p` and one labeled `q`).
* `Papers.arxiv_2409_01651.cjSet`: the finite set of non-special real nodes lying in `J`.
* `Papers.arxiv_2409_01651.prop43_base_case`: base case `# R_J + 1 ≤ # S` of Proposition 4.3
  when `cjSet J` is empty.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset TauCeti

universe u

/-! ### 1. Real-Interval Walk Lemmas -/

/-- Every combinatorial real dessin contains at least one `p`-labeled special vertex, at least one
`q`-labeled special vertex, and at least two special vertices. -/
theorem exists_special_p_and_q (Γ : CombinatorialDessin.{u}) :
    (∃ vp ∈ Γ.labeledVertices .p, vp ∈ Γ.specialVertices) ∧
    (∃ vq ∈ Γ.labeledVertices .q, vq ∈ Γ.specialVertices) ∧
    2 ≤ Γ.specialVertices.card := by
  obtain ⟨d₀, _⟩ := Γ.realEast_nonempty
  have ⟨hp, hpq, _⟩ := Γ.cycle_rule (Γ.G.faceOf d₀)
  have hq : 0 < Γ.cornerCount (Γ.G.faceOf d₀) .q := hpq ▸ hp
  rw [CombinatorialDessin.cornerCount_def, card_pos] at hp hq
  obtain ⟨dp, hdp⟩ := hp; obtain ⟨dq, hdq⟩ := hq
  let vp := Γ.G.vertexOf dp; let vq := Γ.G.vertexOf dq
  have hvp_l : Γ.label vp = some .p := (mem_filter.mp hdp).2.2
  have hvq_l : Γ.label vq = some .q := (mem_filter.mp hdq).2.2
  have hvp_s : vp ∈ Γ.specialVertices := (Γ.mem_specialVertices_iff vp).mpr (Or.inl hvp_l)
  have hvq_s : vq ∈ Γ.specialVertices := (Γ.mem_specialVertices_iff vq).mpr (Or.inr hvq_l)
  have hne : vp ≠ vq := fun h ↦ by rw [h, hvq_l] at hvp_l; cases hvp_l
  exact ⟨⟨vp, (Γ.mem_labeledVertices_iff .p vp).mpr hvp_l, hvp_s⟩,
    ⟨vq, (Γ.mem_labeledVertices_iff .q vq).mpr hvq_l, hvq_s⟩,
    le_trans (by simp [hne] : 2 ≤ ({vp, vq} : Finset _).card)
      (card_le_card fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx <;>
          [exact hvp_s; exact mem_singleton.mp hx ▸ hvq_s])⟩

private theorem isFwd_east_eq_not_west_of_not_dvd_four (Γ : CombinatorialDessin.{u})
    {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) (hnd4 : ¬ 4 ∣ Γ.G.vertexDegree v) :
    Γ.isFwd (Γ.eastDartOf hv).1 = !Γ.isFwd (Γ.westDartOf hv).1 := by
  let w := (Γ.westDartOf hv).1; let e := (Γ.eastDartOf hv).1
  have hw_v : Γ.G.vertexOf w = v := Γ.vertexOf_westDartOf hv
  have he_v : Γ.G.vertexOf e = v := Γ.vertexOf_eastDartOf hv
  obtain ⟨i, hi⟩ := (Γ.G.vertexCycleEquiv w).surjective ⟨e, he_v.trans hw_v.symm⟩
  have he_pow : (Γ.G.rot ^ i.val) w = e :=
    (Γ.G.vertexCycleEquiv_apply_val w i).symm.trans (congrArg Subtype.val hi)
  have hi_ne0 : i.val ≠ 0 := fun h0 ↦ by
    have hew : e = w := by rw [← he_pow, h0, pow_zero, Perm.one_apply]
    have h1 := (Γ.eastDartOf hv).2.2; have h2 := (Γ.westDartOf hv).2.2
    change Γ.inUpper e = true at h1; change Γ.inUpper w = false at h2
    rw [hew, h2] at h1; cases h1
  have hper : Function.IsPeriodicPt Γ.G.rot (2 * i.val) w := by
    have hc : Γ.conjD ((Γ.G.rot ^ (i.val : ℤ)) w) = (Γ.G.rot ^ (i.val : ℤ)) w := by
      rw [zpow_natCast, he_pow]; exact (Γ.eastDartOf hv).2.1
    rw [Γ.conjD_rot_zpow, (Γ.westDartOf hv).2.1, zpow_neg, Perm.inv_def, Equiv.symm_apply_eq,
      ← Perm.mul_apply, ← zpow_add, ← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul,
      zpow_natCast] at hc
    exact hc.symm
  have hper_dvd : Function.minimalPeriod Γ.G.rot w ∣ 2 * i.val :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
  have hdvd : Γ.G.vertexDegree v ∣ 2 * i.val :=
    (hw_v ▸ Γ.G.vertexDegree_vertexOf_eq_minimalPeriod w).symm ▸ hper_dvd
  obtain ⟨c, hc⟩ := hdvd
  have hi_lt : i.val < Γ.G.vertexDegree v := hw_v ▸ i.2
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi_ne0
  have hc1 : c = 1 := by nlinarith
  have hdeg_eq : Γ.G.vertexDegree v = 2 * i.val := by
    rw [hc1, mul_one] at hc; exact hc.symm
  have hodd : ¬ Even i.val := fun ⟨k, hk⟩ ↦ hnd4 ⟨k, by omega⟩
  have hpow_fwd : ∀ n : ℕ, Γ.isFwd ((Γ.G.rot ^ n) w) =
      (if Even n then Γ.isFwd w else !Γ.isFwd w) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, Γ.isFwd_rot, ih]
      by_cases hm : Even m
      · have hmn : ¬ Even (m + 1) := fun ⟨k, hk⟩ ↦ by obtain ⟨j, rfl⟩ := hm; omega
        simp [hm, hmn]
      · have hmn : Even (m + 1) := by
          rcases Nat.even_or_odd m with h | ⟨j, rfl⟩
          · exact absurd h hm
          · exact ⟨j + 1, by omega⟩
        simp [hm, hmn]
  change Γ.isFwd e = !Γ.isFwd w
  rw [← he_pow, hpow_fwd i.val]; simp [hodd]

private theorem real_step_eastDart (Γ : CombinatorialDessin.{u}) {x y : Γ.G.Vertex}
    (hstep : Γ.NextRealVertex x y) (hx : Γ.IsRealVertex x) (hy : Γ.IsRealVertex y) :
    let ex := (Γ.eastDartOf hx).1
    let wy := (Γ.westDartOf hy).1
    Γ.G.edgeRev ex = wy ∧ Γ.edgeType wy = Γ.edgeType ex ∧ Γ.isFwd wy = !Γ.isFwd ex ∧
      Γ.nextReal (Γ.eastDartOf hx) = Γ.eastDartOf hy := by
  intro ex wy
  obtain ⟨d, hd_c, hd_u, hdx, hdy⟩ := hstep
  have hd_eq : d = ex := congrArg Subtype.val
    ((Γ.eastDartOf_eq_iff hx ⟨d, hd_c, hd_u⟩).mpr hdx).symm
  have hrev_in : Γ.inUpper (Γ.G.edgeRev ex) = false := by
    have hne := (Γ.real_dart_iff ex).mp (Γ.eastDartOf hx).2.1
    rw [(Γ.eastDartOf hx).2.2] at hne
    cases h : Γ.inUpper (Γ.G.edgeRev ex) <;> simp_all
  have hrev_v : Γ.G.vertexOf (Γ.G.edgeRev ex) = y := hd_eq ▸ hdy
  have hrev_w : Γ.G.edgeRev ex = wy := by
    obtain ⟨d₀, _, huniq⟩ := Γ.existsUnique_realDart_of_isRealVertex hy false
    exact (huniq (Γ.G.edgeRev ex)
      ⟨by rw [Γ.conjD_edgeRev, (Γ.eastDartOf hx).2.1], hrev_in, hrev_v⟩).trans
      (huniq wy ⟨(Γ.westDartOf hy).2.1, (Γ.westDartOf hy).2.2,
        Γ.vertexOf_westDartOf hy⟩).symm
  refine ⟨hrev_w, by rw [← hrev_w, Γ.edgeType_edgeRev], by rw [← hrev_w, Γ.isFwd_edgeRev], ?_⟩
  rw [eq_comm, Γ.eastDartOf_eq_iff hy (Γ.nextReal (Γ.eastDartOf hx)),
    Γ.vertexOf_nextReal]
  exact hrev_v

private theorem edgeType_east_eq_west_of_unlabeled (Γ : CombinatorialDessin.{u})
    {v : Γ.G.Vertex} (hv : Γ.IsRealVertex v) (hunl : Γ.label v = none) :
    Γ.edgeType (Γ.eastDartOf hv).1 = Γ.edgeType (Γ.westDartOf hv).1 := by
  obtain ⟨k, hk⟩ := Γ.G.vertexOf_eq_vertexOf_iff.mp
    ((Γ.vertexOf_westDartOf hv).trans (Γ.vertexOf_eastDartOf hv).symm)
  let f (d : Γ.G.D) : ZMod 3 :=
    if Γ.label (Γ.G.vertexOf d) = none then Γ.edgeType d else 0
  have hf_rot (d : Γ.G.D) : f (Γ.G.rot d) = f d := by
    dsimp only [f]; rw [Γ.G.vertexOf_rot]
    by_cases hl : Γ.label (Γ.G.vertexOf d) = none
    · simp [hl, Γ.edgeType_unlabeled d hl]
    · simp [hl]
  have heq := eq_of_sameCycle hf_rot ⟨k, hk⟩
  dsimp only [f] at heq
  rw [Γ.vertexOf_westDartOf hv, Γ.vertexOf_eastDartOf hv, hunl] at heq
  simpa using heq.symm

private theorem chain_between_r_has_p_and_q (Γ : CombinatorialDessin.{u})
    {r₁ r₂ : Γ.G.Vertex} {mid : List Γ.G.Vertex}
    (hall_real : ∀ v ∈ ([r₁] ++ mid ++ [r₂]), Γ.IsRealVertex v)
    (hchain : ([r₁] ++ mid ++ [r₂]).IsChain Γ.NextRealVertex)
    (hr₁ : Γ.label r₁ = some .r) (hr₂ : Γ.label r₂ = some .r)
    (hno_r : ∀ y ∈ mid, Γ.label y ≠ some .r)
    (hnd4 : ∀ y ∈ mid, ¬ 4 ∣ Γ.G.vertexDegree y) :
    (∃ vp ∈ mid, Γ.label vp = some .p) ∧ (∃ vq ∈ mid, Γ.label vq = some .q) := by
  let hr₁_real := hall_real r₁ (by simp)
  let hr₂_real := hall_real r₂ (by simp)
  let b := Γ.isFwd (Γ.eastDartOf hr₁_real).1
  have hwalk : ∀ (u : Γ.G.Vertex) (rest : List Γ.G.Vertex),
      (u :: rest ++ [r₂]).IsChain Γ.NextRealVertex →
      (hu : Γ.IsRealVertex u) →
      (∀ y ∈ rest, Γ.IsRealVertex y ∧ Γ.label y ≠ some .r ∧ ¬ 4 ∣ Γ.G.vertexDegree y) →
      Γ.isFwd (Γ.eastDartOf hu).1 = b →
      ∀ (L : DessinLabel) (t : ZMod 3),
        (L = .q ∧ t = 2 ∨ L = .p ∧ t = 1) →
        (∀ y ∈ rest, Γ.label y = none ∨ Γ.label y = some L) →
        (Γ.edgeType (Γ.eastDartOf hu).1 = t ↔
          Γ.edgeType (Γ.westDartOf hr₂_real).1 = t) := by
    intro u rest; induction rest generalizing u with
    | nil =>
      intro hc hu _ _ _ t _ _
      have hs := (List.isChain_cons_cons.mp hc).1
      exact ⟨fun h ↦ (real_step_eastDart Γ hs hu hr₂_real).2.1.trans h,
        fun h ↦ (real_step_eastDart Γ hs hu hr₂_real).2.1.symm.trans h⟩
    | cons y rest' ih =>
      intro hc hu hrest hfwd L t hLt hallL
      have ⟨hy_real, _, hy_nd4⟩ := hrest y List.mem_cons_self
      have hs := real_step_eastDart Γ (List.isChain_cons_cons.mp hc).1 hu hy_real
      have hy_fwd : Γ.isFwd (Γ.eastDartOf hy_real).1 = b := by
        rw [isFwd_east_eq_not_west_of_not_dvd_four Γ hy_real hy_nd4, hs.2.2.1,
          Bool.not_not, hfwd]
      have hih := ih y (List.isChain_cons_cons.mp hc).2 hy_real
        (fun z hz ↦ hrest z (List.mem_cons_of_mem _ hz)) hy_fwd L t hLt
        (fun z hz ↦ hallL z (List.mem_cons_of_mem _ hz))
      have hwy_eq_eu :
          Γ.edgeType (Γ.westDartOf hy_real).1 = Γ.edgeType (Γ.eastDartOf hu).1 := hs.2.1
      rcases hallL y List.mem_cons_self with hy_none | hy_L
      · have hey := edgeType_east_eq_west_of_unlabeled Γ hy_real hy_none
        rw [← hwy_eq_eu, ← hey]; exact hih
      · have hnot_w : Γ.edgeType (Γ.westDartOf hy_real).1 ≠ t := by
          rw [Γ.edgeType_label _ L
            ((congrArg Γ.label (Γ.vertexOf_westDartOf hy_real)).trans hy_L)]
          rcases hLt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            cases Γ.isFwd (Γ.westDartOf hy_real).1 <;> decide
        have hnot_e : Γ.edgeType (Γ.eastDartOf hy_real).1 ≠ t := by
          rw [Γ.edgeType_label _ L
            ((congrArg Γ.label (Γ.vertexOf_eastDartOf hy_real)).trans hy_L)]
          rcases hLt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            cases Γ.isFwd (Γ.eastDartOf hy_real).1 <;> decide
        exact ⟨fun h ↦ absurd (hwy_eq_eu.trans h) hnot_w,
          fun h ↦ absurd (hih.mpr h) hnot_e⟩
  have hchain' : (r₁ :: mid ++ [r₂]).IsChain Γ.NextRealVertex := by simpa using hchain
  have hmid_info :
      ∀ y ∈ mid, Γ.IsRealVertex y ∧ Γ.label y ≠ some .r ∧ ¬ 4 ∣ Γ.G.vertexDegree y :=
    fun y hy ↦ ⟨hall_real y (by simp [hy]), hno_r y hy, hnd4 y hy⟩
  have he₁_type :
      Γ.edgeType (Γ.eastDartOf hr₁_real).1 = (.r : DessinLabel).outEdgeType b :=
    Γ.edgeType_label _ .r
      ((congrArg Γ.label (Γ.vertexOf_eastDartOf hr₁_real)).trans hr₁)
  have hw₂_fwd : Γ.isFwd (Γ.westDartOf hr₂_real).1 = !b := by
    have hfw : ∀ (u : Γ.G.Vertex) (rest : List Γ.G.Vertex),
        (u :: rest ++ [r₂]).IsChain Γ.NextRealVertex → (hu : Γ.IsRealVertex u) →
        (∀ y ∈ rest, Γ.IsRealVertex y ∧ ¬ 4 ∣ Γ.G.vertexDegree y) →
        Γ.isFwd (Γ.eastDartOf hu).1 = b → Γ.isFwd (Γ.westDartOf hr₂_real).1 = !b := by
      intro u rest; induction rest generalizing u with
      | nil =>
        intro hc hu _ hfu
        exact (real_step_eastDart Γ (List.isChain_cons_cons.mp hc).1 hu hr₂_real).2.2.1.trans
          (congrArg Bool.not hfu)
      | cons y rest' ih =>
        intro hc hu hr hfu
        have ⟨hy_r, hy_nd⟩ := hr y List.mem_cons_self
        have hs := real_step_eastDart Γ (List.isChain_cons_cons.mp hc).1 hu hy_r
        refine ih y (List.isChain_cons_cons.mp hc).2 hy_r
          (fun z hz ↦ hr z (List.mem_cons_of_mem _ hz)) ?_
        rw [isFwd_east_eq_not_west_of_not_dvd_four Γ hy_r hy_nd, hs.2.2.1, Bool.not_not, hfu]
    exact hfw r₁ mid hchain' hr₁_real
      (fun y hy ↦ ⟨(hmid_info y hy).1, (hmid_info y hy).2.2⟩) rfl
  have hw₂_type :
      Γ.edgeType (Γ.westDartOf hr₂_real).1 = (.r : DessinLabel).outEdgeType (!b) := by
    rw [← hw₂_fwd]
    exact Γ.edgeType_label _ .r
      ((congrArg Γ.label (Γ.vertexOf_westDartOf hr₂_real)).trans hr₂)
  refine ⟨by
      by_contra hno_p
      have hall_q : ∀ y ∈ mid, Γ.label y = none ∨ Γ.label y = some .q := fun y hy ↦ by
        rcases hl : Γ.label y with _ | L
        · exact Or.inl rfl
        · cases L
          · exact False.elim (hno_p ⟨y, hy, hl⟩)
          · exact Or.inr rfl
          · exact False.elim (hno_r y hy hl)
      have hiff := hwalk r₁ mid hchain' hr₁_real hmid_info rfl .q 2 (Or.inl ⟨rfl, rfl⟩) hall_q
      rw [he₁_type, hw₂_type] at hiff
      rcases Bool.dichotomy (Γ.isFwd (Γ.eastDartOf hr₁_real).1) with hb | hb <;>
        simp only [b, hb] at hiff <;> revert hiff <;> decide,
    by
      by_contra hno_q
      have hall_p : ∀ y ∈ mid, Γ.label y = none ∨ Γ.label y = some .p := fun y hy ↦ by
        rcases hl : Γ.label y with _ | L
        · exact Or.inl rfl
        · cases L
          · exact Or.inr rfl
          · exact False.elim (hno_q ⟨y, hy, hl⟩)
          · exact False.elim (hno_r y hy hl)
      have hiff :=
        hwalk r₁ mid hchain' hr₁_real hmid_info rfl .p 1 (Or.inr ⟨rfl, rfl⟩) hall_p
      rw [he₁_type, hw₂_type] at hiff
      rcases Bool.dichotomy (Γ.isFwd (Γ.eastDartOf hr₁_real).1) with hb | hb <;>
        simp only [b, hb] at hiff <;> revert hiff <;> decide⟩

private theorem split_consec_pred {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ (l : List α), (l.filter P).length ≥ 2 →
      ∃ pre r₁ mid r₂ suf,
        l = pre ++ [r₁] ++ mid ++ [r₂] ++ suf ∧
        P r₁ ∧ P r₂ ∧ (∀ y ∈ pre, ¬ P y) ∧ (∀ y ∈ mid, ¬ P y)
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : P x
    · rw [List.filter_cons_of_pos (p := fun b ↦ decide (P b)) (decide_eq_true hx),
        List.length_cons] at h
      have h1 : 1 ≤ (xs.filter P).length := by omega
      have hmem : ∃ z ∈ xs, P z := by
        obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos h1
        exact ⟨z, (List.mem_filter.mp hz).1, of_decide_eq_true (List.mem_filter.mp hz).2⟩
      have hfirst : ∀ m : List α, (∃ z ∈ m, P z) →
          ∃ mid r₂ suf, m = mid ++ [r₂] ++ suf ∧ P r₂ ∧ ∀ y ∈ mid, ¬ P y := by
        intro m; induction m with
        | nil => rintro ⟨_, hm, _⟩; cases hm
        | cons a ms ihm =>
          intro hex
          by_cases ha : P a
          · exact ⟨[], a, ms, rfl, ha, fun _ hy ↦ absurd hy List.not_mem_nil⟩
          · obtain ⟨z, hz, hpz⟩ := hex
            rcases List.mem_cons.mp hz with rfl | hzs
            · exact absurd hpz ha
            · obtain ⟨mid, r₂, suf, heq, hr₂, hmid⟩ := ihm ⟨z, hzs, hpz⟩
              refine ⟨a :: mid, r₂, suf, by simp [heq], hr₂, fun y hy ↦ ?_⟩
              rcases List.mem_cons.mp hy with rfl | hym <;> [exact ha; exact hmid y hym]
      obtain ⟨mid, r₂, suf, heq, hr₂, hmid⟩ := hfirst xs hmem
      exact ⟨[], x, mid, r₂, suf, by simp [heq, List.append_assoc], hx, hr₂,
        fun _ hy ↦ absurd hy List.not_mem_nil, hmid⟩
    · rw [List.filter_cons_of_neg (p := fun b ↦ decide (P b)) (mt of_decide_eq_true hx)] at h
      obtain ⟨pre, r₁, mid, r₂, suf, heq, hr₁, hr₂, hpre, hmid⟩ := split_consec_pred P xs h
      refine ⟨x :: pre, r₁, mid, r₂, suf, by simp [heq, List.append_assoc], hr₁, hr₂,
        fun y hy ↦ ?_, hmid⟩
      rcases List.mem_cons.mp hy with rfl | hyp <;> [exact hx; exact hpre y hyp]

private theorem two_mul_pred_le_spec_of_no_cj (Γ : CombinatorialDessin.{u}) :
    ∀ (l : List Γ.G.Vertex),
      l.Nodup →
      (∀ v ∈ l, Γ.IsRealVertex v) →
      l.IsChain Γ.NextRealVertex →
      (∀ v ∈ l, ¬ (Γ.IsNode v ∧ ¬ Γ.IsSpecial v)) →
      (∀ v ∈ l, Γ.IsSpecial v → ¬ 4 ∣ Γ.G.vertexDegree v) →
      2 * ((l.filter fun v ↦ Γ.label v = some .r).length - 1) ≤
        (l.filter fun v ↦ @decide (Γ.IsSpecial v) (Classical.propDecidable _)).length := by
  intro l
  induction hn : (l.filter fun v ↦ Γ.label v = some .r).length generalizing l with
  | zero => intros; simp
  | succ k ih =>
    intro hnd hall hch hno_cj hnd4
    rcases k with _ | k'
    · simp
    · obtain ⟨pre, r₁, mid, r₂, suf, hl_eq, hr₁, hr₂, hpre_nr, hmid_nr⟩ :=
        split_consec_pred (fun v ↦ Γ.label v = some .r) l (by omega)
      have hsub_real : ∀ v ∈ ([r₁] ++ mid ++ [r₂]), Γ.IsRealVertex v := fun v hv ↦
        hall v (by rw [hl_eq]; simp only [List.mem_append] at hv ⊢; tauto)
      have hsub_ch : ([r₁] ++ mid ++ [r₂]).IsChain Γ.NextRealVertex := by
        have hc : (pre ++ (([r₁] ++ mid ++ [r₂]) ++ suf)).IsChain Γ.NextRealVertex := by
          have hc0 := hch; rw [hl_eq] at hc0
          simp only [List.append_assoc] at hc0 ⊢; exact hc0
        exact hc.right_of_append.left_of_append
      have hmid_nd4 : ∀ y ∈ mid, ¬ 4 ∣ Γ.G.vertexDegree y := fun y hy ↦ by
        have hy_l : y ∈ l := by rw [hl_eq]; simp [hy]
        by_cases hsp : Γ.IsSpecial y
        · exact hnd4 y hy_l hsp
        · have hnn : ¬ Γ.IsNode y := fun hn_y ↦ hno_cj y hy_l ⟨hn_y, hsp⟩
          rw [CombinatorialDessin.IsNode_def] at hnn
          obtain ⟨c, hc⟩ := Γ.even_vertexDegree y
          have hpos := Γ.G.vertexDegree_pos y
          have h2 : Γ.G.vertexDegree y = 2 := by omega
          rw [h2]; decide
      obtain ⟨⟨vp, hvp_m, hvp_l⟩, ⟨vq, hvq_m, hvq_l⟩⟩ :=
        chain_between_r_has_p_and_q Γ hsub_real hsub_ch hr₁ hr₂ hmid_nr hmid_nd4
      have hvp_s : @decide (Γ.IsSpecial vp) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) (Or.inl hvp_l)
      have hvq_s : @decide (Γ.IsSpecial vq) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) (Or.inr hvq_l)
      have hpq_ne : vp ≠ vq := fun h ↦ by rw [h, hvq_l] at hvp_l; cases hvp_l
      have hmid_nd : mid.Nodup := by
        have h1 := hnd; rw [hl_eq] at h1
        simp only [List.append_assoc] at h1
        exact (List.nodup_cons.mp (List.nodup_append.mp h1).2.1).2 |>
          fun h ↦ (List.nodup_append.mp h).1
      have hmid_ge2 : 2 ≤ (mid.filter fun v ↦
          @decide (Γ.IsSpecial v) (Classical.propDecidable _)).length := by
        have hnd_f : (mid.filter fun v ↦
            @decide (Γ.IsSpecial v) (Classical.propDecidable _)).Nodup := hmid_nd.filter _
        rw [← List.toFinset_card_of_nodup hnd_f]
        refine le_trans (by simp [hpq_ne] : 2 ≤ ({vp, vq} : Finset _).card) (card_le_card ?_)
        intro x hx; rw [List.mem_toFinset, List.mem_filter]
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨hvp_m, hvp_s⟩
        · rw [mem_singleton.mp hx]; exact ⟨hvq_m, hvq_s⟩
      let tail := [r₂] ++ suf
      have htail_r : (tail.filter fun v ↦ Γ.label v = some .r).length = k' + 1 := by
        have hf := congrArg (fun m ↦ (m.filter fun v ↦ Γ.label v = some .r).length) hl_eq
        have hp0 : (pre.filter fun v ↦ Γ.label v = some .r) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hpre_nr y hy]
        have hm0 : (mid.filter fun v ↦ Γ.label v = some .r) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hmid_nr y hy]
        have hr1_f : ([r₁].filter fun v ↦ Γ.label v = some .r) = [r₁] := by simp [hr₁]
        have hr2_f : ([r₂].filter fun v ↦ Γ.label v = some .r) = [r₂] := by simp [hr₂]
        simp only [List.filter_append, List.length_append, hp0, hm0, hr1_f, hr2_f,
          List.length_nil, List.length_cons] at hf
        simp only [tail, List.filter_append, List.length_append, hr2_f, List.length_cons,
          List.length_nil]
        omega
      have htail_sub : ∀ v ∈ tail, v ∈ l := fun v hv ↦ by
        rw [hl_eq]; simp only [tail, List.mem_append] at hv ⊢; tauto
      have htail_nd : tail.Nodup := by
        have h1 := hnd; rw [hl_eq] at h1
        have h2 : ((pre ++ [r₁] ++ mid) ++ tail).Nodup := by
          simp only [tail, List.append_assoc] at h1 ⊢; exact h1
        exact (List.nodup_append.mp h2).2.1
      have htail_ch : tail.IsChain Γ.NextRealVertex := by
        have hc : ((pre ++ [r₁] ++ mid) ++ tail).IsChain Γ.NextRealVertex := by
          have hc0 := hch; rw [hl_eq] at hc0
          simp only [tail, List.append_assoc] at hc0 ⊢; exact hc0
        exact hc.right_of_append
      have hih := ih tail htail_r htail_nd (fun v hv ↦ hall v (htail_sub v hv))
        htail_ch (fun v hv ↦ hno_cj v (htail_sub v hv)) (fun v hv ↦ hnd4 v (htail_sub v hv))
      have hsp_split : (l.filter fun v ↦
            @decide (Γ.IsSpecial v) (Classical.propDecidable _)).length ≥
          (mid.filter fun v ↦
            @decide (Γ.IsSpecial v) (Classical.propDecidable _)).length +
          (tail.filter fun v ↦
            @decide (Γ.IsSpecial v) (Classical.propDecidable _)).length := by
        have hl' : l = pre ++ [r₁] ++ mid ++ tail := by
          simp [tail, hl_eq, List.append_assoc]
        rw [hl']; simp only [List.filter_append, List.length_append]; omega
      omega

/-! ### 2. Non-Special Interval Nodes and Proposition 4.3 Base Case -/

/-- Number of `r`-labeled vertices in `J` equals the count of `r`-labeled entries in
`J.verts`. -/
theorem card_rVertices_eq_length_filter {Γ : CombinatorialDessin.{u}}
    (J : Γ.RealInterval) :
    J.rVertices.card = (J.verts.filter fun v ↦ Γ.label v = some .r).length := by
  have h1 : J.rVertices = (J.verts.filter fun v ↦ Γ.label v = some .r).toFinset := by
    ext x; simp [CombinatorialDessin.RealInterval.mem_rVertices_iff]
  rw [h1, List.toFinset_card_of_nodup (J.nodup.filter _)]

/-- Finite set of non-special real nodes lying inside the real open interval `J`. -/
noncomputable def cjSet {Γ : CombinatorialDessin.{u}} (J : Γ.RealInterval) :
    Finset Γ.G.Vertex :=
  @Finset.filter Γ.G.Vertex (fun v ↦ Γ.IsNode v ∧ ¬ Γ.IsSpecial v)
    (Classical.decPred _) J.verts.toFinset

/-- Definitional equation for `cjSet`. -/
theorem cjSet_def {Γ : CombinatorialDessin.{u}} (J : Γ.RealInterval) :
    cjSet J = @Finset.filter Γ.G.Vertex (fun v ↦ Γ.IsNode v ∧ ¬ Γ.IsSpecial v)
      (Classical.decPred _) J.verts.toFinset := by rfl

/-- Membership characterization for `cjSet J`. -/
@[simp] theorem mem_cjSet_iff {Γ : CombinatorialDessin.{u}} (J : Γ.RealInterval)
    (v : Γ.G.Vertex) :
    v ∈ cjSet J ↔ v ∈ J.verts ∧ Γ.IsNode v ∧ ¬ Γ.IsSpecial v := by
  rw [cjSet_def, @Finset.mem_filter _ _ (Classical.decPred _), List.mem_toFinset]

/-- Base case `(cjSet J).card = 0` of Proposition 4.3 on a
simple half-disk dessin `H`: `# R_J + 1 ≤ # S`. -/
theorem prop43_base_case (H : HalfDessin.{0})
    (J : H.toCombinatorialDessin.RealInterval)
    (hSimple : H.toCombinatorialDessin.IsSimpleDessin)
    (hno_cj : (cjSet J).card = 0)
    (hNotDvd4 : ∀ x ∈ J.verts, H.toCombinatorialDessin.IsSpecial x →
      ¬ 4 ∣ H.toCombinatorialDessin.G.vertexDegree x) :
    J.rVertices.card + 1 ≤ H.toCombinatorialDessin.specialVertices.card := by
  classical
  let Γ := H.toCombinatorialDessin
  change J.rVertices.card + 1 ≤ Γ.specialVertices.card
  have hno : ∀ v ∈ J.verts, ¬ (Γ.IsNode v ∧ ¬ Γ.IsSpecial v) := fun v hv hc ↦ by
    have hmem : v ∈ cjSet J := (mem_cjSet_iff J v).mpr ⟨hv, hc⟩
    exact Finset.card_eq_zero.mp hno_cj ▸ hmem |> notMem_empty v
  have h2 := (exists_special_p_and_q Γ).2.2
  have hsp_le : (J.verts.filter fun v ↦
      @decide (Γ.IsSpecial v) (Classical.propDecidable _)).length ≤
      Γ.specialVertices.card := by
    rw [← List.toFinset_card_of_nodup (J.nodup.filter _)]
    refine card_le_card fun x hx ↦ ?_
    rw [List.mem_toFinset, List.mem_filter] at hx
    exact (Γ.mem_specialVertices_iff x).mpr
      (@of_decide_eq_true _ (Classical.propDecidable _) hx.2)
  have hmult :=
    two_mul_pred_le_spec_of_no_cj Γ J.verts J.nodup J.all_real J.isChain hno hNotDvd4
  rw [← card_rVertices_eq_length_filter J] at hmult
  by_cases hr1 : J.rVertices.card ≤ 1
  · omega
  · by_cases hr3 : 3 ≤ J.rVertices.card
    · omega
    · have hr2 : J.rVertices.card = 2 := by omega
      by_contra hlt
      have hScard : Γ.specialVertices.card = 2 := by omega
      have hlen2 : (J.verts.filter fun v ↦ Γ.label v = some .r).length = 2 :=
        (card_rVertices_eq_length_filter J).symm.trans hr2
      obtain ⟨pre, r₁, mid, r₂, suf, hl_eq, hr₁_b, hr₂_b, _, hmid_nr⟩ :=
        split_consec_pred (fun v ↦ Γ.label v = some .r) J.verts (by omega)
      have hr₁_l : Γ.label r₁ = some .r := hr₁_b
      have hr₂_l : Γ.label r₂ = some .r := hr₂_b
      have hr₁_ne_r₂ : r₁ ≠ r₂ := fun h ↦ by
        have hnd : J.verts.Nodup := J.nodup
        rw [hl_eq] at hnd
        simp only [List.append_assoc] at hnd
        have hnd' := (List.nodup_append.mp hnd).2.1
        rw [h] at hnd'
        exact (List.nodup_cons.mp hnd').1 (List.mem_append_right mid List.mem_cons_self)
      have hmid_sub : ∀ x ∈ mid, x ∈ J.verts := fun x hx ↦ by
        rw [hl_eq]; simp only [List.mem_append] at hx ⊢; exact Or.inl (Or.inl (Or.inr hx))
      have hsub_real : ∀ v ∈ ([r₁] ++ mid ++ [r₂]), Γ.IsRealVertex v := fun v hv ↦
        J.all_real v (by rw [hl_eq]; simp only [List.mem_append] at hv ⊢; tauto)
      have hsub_ch : ([r₁] ++ mid ++ [r₂]).IsChain Γ.NextRealVertex := by
        have hc : (pre ++ (([r₁] ++ mid ++ [r₂]) ++ suf)).IsChain Γ.NextRealVertex := by
          have hc0 : J.verts.IsChain Γ.NextRealVertex := J.isChain
          rw [hl_eq] at hc0
          simp only [List.append_assoc] at hc0 ⊢; exact hc0
        exact hc.right_of_append.left_of_append
      have hmid_nd4 : ∀ y ∈ mid, ¬ 4 ∣ Γ.G.vertexDegree y := fun y hy ↦ by
        by_cases hsp : Γ.IsSpecial y
        · exact hNotDvd4 y (hmid_sub y hy) hsp
        · have hnn : ¬ Γ.IsNode y := fun hn_y ↦ hno y (hmid_sub y hy) ⟨hn_y, hsp⟩
          rw [CombinatorialDessin.IsNode_def] at hnn
          obtain ⟨c, hc⟩ := Γ.even_vertexDegree y; have := Γ.G.vertexDegree_pos y
          have h2d : Γ.G.vertexDegree y = 2 := by omega
          rw [h2d]; decide
      obtain ⟨⟨vp, hvp_m, hvp_l⟩, ⟨vq, hvq_m, hvq_l⟩⟩ :=
        chain_between_r_has_p_and_q Γ hsub_real hsub_ch hr₁_l hr₂_l hmid_nr hmid_nd4
      have hpq_ne : vp ≠ vq := fun h ↦ by rw [h, hvq_l] at hvp_l; cases hvp_l
      have hS_eq : Γ.specialVertices = {vp, vq} := (eq_of_subset_of_card_le
        (fun x hx ↦ by
          rcases mem_insert.mp hx with hxv | hx
          · rw [hxv]; exact (Γ.mem_specialVertices_iff vp).mpr (Or.inl hvp_l)
          · rw [mem_singleton.mp hx]; exact (Γ.mem_specialVertices_iff vq).mpr (Or.inr hvq_l))
        (by rw [hScard, card_pair hpq_ne])).symm
      have hspec_in_mid : ∀ x, Γ.IsSpecial x → x ∈ mid := fun x hx ↦ by
        have hmem := (Γ.mem_specialVertices_iff x).mpr hx; rw [hS_eq] at hmem
        rcases mem_insert.mp hmem with rfl | hmem
        · exact hvp_m
        · rw [mem_singleton.mp hmem]; exact hvq_m
      let hr₁_real := hsub_real r₁ (by simp)
      let hr₂_real := hsub_real r₂ (by simp)
      let e₁ := Γ.eastDartOf hr₁_real
      let e₂ := Γ.eastDartOf hr₂_real
      have he₂_ne_e₁ : e₂ ≠ e₁ := fun h ↦ hr₁_ne_r₂.symm
        ((Γ.vertexOf_eastDartOf hr₂_real).symm.trans
          ((congrArg (fun d : Γ.RealEastDart ↦ Γ.G.vertexOf d.1) h).trans
            (Γ.vertexOf_eastDartOf hr₁_real)))
      have hex_node : ∃ z : Γ.G.Vertex, Γ.IsRealVertex z ∧ Γ.IsNode z ∧ ¬ Γ.IsSpecial z := by
        by_contra hno_node
        have hstep_walk : ∀ (n : ℕ) (d : Γ.RealEastDart),
            1 ≤ n →
            ((Γ.nextReal ^ n) d) = e₁ →
            (∀ j < n - 1,
              ¬ Γ.IsSpecial (Γ.G.vertexOf ((Γ.nextReal ^ (j + 1)) d).1)) →
            Γ.isFwd d.1 = Γ.isFwd e₂.1 →
            Γ.edgeType d.1 = (.r : DessinLabel).outEdgeType (Γ.isFwd e₂.1) → False := by
          intro n; induction n with
          | zero => intro _ h1; omega
          | succ k ih =>
            intro d _ hkn hns hfwd htype
            let d' := Γ.nextReal d
            let y := Γ.G.vertexOf d'.1
            have hy_real : Γ.IsRealVertex y := ⟨d'.1, d'.2.1, rfl⟩
            have hd'_eq : Γ.eastDartOf hy_real = d' :=
              (Γ.eastDartOf_eq_iff hy_real d').mpr rfl
            have hstep_dy : Γ.NextRealVertex (Γ.G.vertexOf d.1) y :=
              ⟨d.1, d.2.1, d.2.2, rfl, (Γ.vertexOf_nextReal d).symm⟩
            have hd_real : Γ.IsRealVertex (Γ.G.vertexOf d.1) := ⟨d.1, d.2.1, rfl⟩
            have hd_eq : Γ.eastDartOf hd_real = d := (Γ.eastDartOf_eq_iff hd_real d).mpr rfl
            have hrs := real_step_eastDart Γ hstep_dy hd_real hy_real
            have hwy_type : Γ.edgeType (Γ.westDartOf hy_real).1 = Γ.edgeType d.1 := by
              simpa [hd_eq] using hrs.2.1
            have hwy_fwd : Γ.isFwd (Γ.westDartOf hy_real).1 = !Γ.isFwd e₂.1 := by
              have := hrs.2.2.1; rw [hd_eq, hfwd] at this; exact this
            rcases k with _ | k'
            · rw [pow_one] at hkn
              have hy_r₁ : y = r₁ := by
                dsimp only [y, d']; rw [hkn]; exact Γ.vertexOf_eastDartOf hr₁_real
              have h1 := Γ.edgeType_label (Γ.westDartOf hy_real).1 .r
                ((congrArg Γ.label (Γ.vertexOf_westDartOf hy_real)).trans
                  (hy_r₁ ▸ hr₁_l))
              rw [hwy_type, htype, hwy_fwd] at h1
              rcases Bool.dichotomy (Γ.isFwd e₂.1) with hb | hb <;>
                simp only [hb] at h1 <;> exact absurd h1 (by decide)
            · have hy_ns : ¬ Γ.IsSpecial y := by
                simpa [y, d', pow_one] using hns 0 (by omega)
              have hy_nn : ¬ Γ.IsNode y := fun hny ↦ hno_node ⟨y, hy_real, hny, hy_ns⟩
              have hy_nd4 : ¬ 4 ∣ Γ.G.vertexDegree y := by
                rw [CombinatorialDessin.IsNode_def] at hy_nn
                obtain ⟨c, hc⟩ := Γ.even_vertexDegree y; have := Γ.G.vertexDegree_pos y
                have h2d : Γ.G.vertexDegree y = 2 := by omega
                rw [h2d]; decide
              have hd'_fwd : Γ.isFwd d'.1 = Γ.isFwd e₂.1 := by
                have hf := isFwd_east_eq_not_west_of_not_dvd_four Γ hy_real hy_nd4
                rw [hd'_eq, hwy_fwd, Bool.not_not] at hf; exact hf
              have hd'_type : Γ.edgeType d'.1 =
                  (.r : DessinLabel).outEdgeType (Γ.isFwd e₂.1) := by
                rcases hl : Γ.label y with _ | L
                · have hu := edgeType_east_eq_west_of_unlabeled Γ hy_real hl
                  rw [hd'_eq] at hu; exact hu.trans (hwy_type.trans htype)
                · cases L
                  · exact absurd (Or.inl hl) hy_ns
                  · exact absurd (Or.inr hl) hy_ns
                  · have h1 := Γ.edgeType_label (Γ.westDartOf hy_real).1 .r
                      ((congrArg Γ.label (Γ.vertexOf_westDartOf hy_real)).trans hl)
                    rw [hwy_type, htype, hwy_fwd] at h1
                    rcases Bool.dichotomy (Γ.isFwd e₂.1) with hb | hb <;>
                      simp only [hb] at h1 <;> exact absurd h1 (by decide)
              exact ih d' (by omega)
                (by rw [pow_succ, Perm.mul_apply] at hkn; exact hkn)
                (fun j hj ↦ by
                  have h := hns (j + 1) (by omega)
                  rw [pow_succ, Perm.mul_apply] at h; exact h)
                hd'_fwd hd'_type
        have hsub_nd : ([r₁] ++ mid ++ [r₂]).Nodup := by
          have hnd0 : J.verts.Nodup := J.nodup
          rw [hl_eq] at hnd0
          have h1 : (pre ++ (([r₁] ++ mid ++ [r₂]) ++ suf)).Nodup := by
            simp only [List.append_assoc] at hnd0 ⊢; exact hnd0
          exact (List.nodup_append.mp (List.nodup_append.mp h1).2.1).1
        have hidx : ∀ (t : List Γ.G.Vertex) (u : Γ.G.Vertex),
            (u :: t ++ [r₂]).IsChain Γ.NextRealVertex →
            (hu : Γ.IsRealVertex u) → (∀ z ∈ t, Γ.IsRealVertex z) →
            (Γ.nextReal ^ (t.length + 1)) (Γ.eastDartOf hu) = e₂ ∧
              ∀ k : Fin t.length,
                Γ.G.vertexOf ((Γ.nextReal ^ (k.val + 1)) (Γ.eastDartOf hu)).1 = t[k] := by
          intro t; induction t with
          | nil =>
            intro u hc hu _
            refine ⟨?_, fun k ↦ Fin.elim0 k⟩
            rw [List.length_nil, zero_add, pow_one]
            exact (real_step_eastDart Γ (List.isChain_cons_cons.mp hc).1 hu hr₂_real).2.2.2
          | cons a ts iht =>
            intro u hc hu ht_r
            have ha_r := ht_r a List.mem_cons_self
            have hs :=
              (real_step_eastDart Γ (List.isChain_cons_cons.mp hc).1 hu ha_r).2.2.2
            obtain ⟨h1, h2⟩ := iht a (List.isChain_cons_cons.mp hc).2 ha_r
              (fun z hz ↦ ht_r z (List.mem_cons_of_mem _ hz))
            refine ⟨by rw [List.length_cons, pow_succ, Perm.mul_apply, hs]; exact h1,
              fun k ↦ ?_⟩
            rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
            · simp only [Fin.val_zero, zero_add, pow_one, hs]
              exact Γ.vertexOf_eastDartOf ha_r
            · simp only [Fin.val_succ]
              have hstep_pow : (Γ.nextReal ^ (k'.val + 1 + 1)) (Γ.eastDartOf hu) =
                  (Γ.nextReal ^ (k'.val + 1)) (Γ.eastDartOf ha_r) := by
                rw [pow_succ, Perm.mul_apply, hs]
              rw [hstep_pow]; exact h2 k'
        obtain ⟨hm_eq_e₂, hm_verts⟩ := hidx mid r₁ hsub_ch hr₁_real
          (fun z hz ↦ hsub_real z (by simp [hz]))
        let p := Function.minimalPeriod Γ.nextReal e₁
        have hp_pos : 0 < p :=
          Function.minimalPeriod_pos_of_mem_periodicPts
            (Γ.nextReal.injective.mem_periodicPts e₁)
        have hlt_p : mid.length + 1 < p := by
          by_contra hge
          have hle : p ≤ mid.length + 1 := by omega
          have hp_eq : (Γ.nextReal ^ p) e₁ = e₁ := by
            rw [Perm.coe_pow, Function.iterate_minimalPeriod]
          by_cases hpe : p = mid.length + 1
          · exact he₂_ne_e₁ (hm_eq_e₂.symm.trans (hpe ▸ hp_eq))
          · let kp : Fin mid.length := ⟨p - 1, by omega⟩
            have hvk := hm_verts kp
            have hk1 : kp.val + 1 = p := by dsimp only [kp]; omega
            rw [hk1, hp_eq, Γ.vertexOf_eastDartOf hr₁_real] at hvk
            have hr₁_mem_mid : r₁ ∈ mid := hvk ▸ List.getElem_mem _
            exact (List.nodup_cons.mp hsub_nd).1 (by simp [hr₁_mem_mid])
        let n_rem := p - (mid.length + 1)
        have hn_pos : 1 ≤ n_rem := by omega
        have hn_eq_e₁ : (Γ.nextReal ^ n_rem) e₂ = e₁ := by
          rw [← hm_eq_e₂, ← Perm.mul_apply, ← pow_add,
            (by omega : n_rem + (mid.length + 1) = p),
            Perm.coe_pow, Function.iterate_minimalPeriod]
        have hn_no_spec : ∀ j < n_rem - 1,
            ¬ Γ.IsSpecial (Γ.G.vertexOf ((Γ.nextReal ^ (j + 1)) e₂).1) := fun j hj hsp ↦ by
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (hspec_in_mid _ hsp)
          have hv1 := hm_verts ⟨idx, hidx_lt⟩
          change _ = mid[idx] at hv1
          rw [hidx_eq] at hv1
          let d_a := (Γ.nextReal ^ (idx + 1)) e₁
          let d_b := (Γ.nextReal ^ (j + 1)) e₂
          have hda_r : Γ.IsRealVertex (Γ.G.vertexOf d_a.1) := ⟨d_a.1, d_a.2.1, rfl⟩
          have hd_ab : d_a = d_b := by
            have h1 : Γ.eastDartOf hda_r = d_a := (Γ.eastDartOf_eq_iff hda_r d_a).mpr rfl
            have h2 : Γ.eastDartOf hda_r = d_b :=
              (Γ.eastDartOf_eq_iff hda_r d_b).mpr hv1.symm
            exact h1.symm.trans h2
          have hd_b_pow : d_b = (Γ.nextReal ^ (j + 1 + (mid.length + 1))) e₁ := by
            dsimp only [d_b]; rw [← hm_eq_e₂, ← Perm.mul_apply, ← pow_add]
          rw [hd_b_pow] at hd_ab
          have hinj := Set.InjOn.eq_iff
            (f := fun t : ℕ ↦ (Γ.nextReal ^ t) e₁)
            (by
              intro a ha b hb hab
              exact Function.iterate_injOn_Iio_minimalPeriod ha hb
                (by simpa [Perm.coe_pow] using hab))
            (Set.mem_Iio.mpr (by omega : idx + 1 < p))
            (Set.mem_Iio.mpr (by omega : j + 1 + (mid.length + 1) < p))
          have hidx_eq_j : idx + 1 = j + 1 + (mid.length + 1) := hinj.mp hd_ab
          omega
        exact hstep_walk n_rem e₂ hn_pos hn_eq_e₁ hn_no_spec rfl
          (Γ.edgeType_label _ .r
            ((congrArg Γ.label (Γ.vertexOf_eastDartOf hr₂_real)).trans hr₂_l))
      obtain ⟨z, hz_real, hz_node, hz_ns⟩ := hex_node
      obtain ⟨y, hy_real, _, hN⟩ := hSimple.2 z hz_real hz_node hz_ns
      obtain ⟨wu, rfl⟩ := (isRealVertex_iff_exists_bdryVert H z).mp hz_real
      obtain ⟨wv, rfl⟩ := (isRealVertex_iff_exists_bdryVert H y).mp hy_real
      have hdeg_z4 := (hSimple.1 _ hz_node hz_ns).1
      rw [vertexDegree_bdryVert] at hdeg_z4
      have hdeg_u3 : H.G.vertexDegree (H.G.vertexOf wu.1) = 3 := by
        have := H.G.vertexDegree_pos (H.G.vertexOf wu.1); omega
      have hwu_ne : wu ≠ wv := fun h ↦
        ne_of_areNeighbors_of_deg_three hdeg_u3 (h ▸ hN)
      obtain ⟨C, hCwu, hCwv⟩ := chordData_of_areNeighbors hwu_ne hN
      have hsp_u : ¬ isSpecH H (H.G.vertexOf C.e) := by
        rw [isSpecH_def, ← C.hu, hCwu, ← baseVertOf_bdryVert H wu]
        exact fun h ↦ hz_ns ((isSpecial_iff_baseVertOf H _).mpr h)
      have hsum := card_specialVertices_split C
      have h2t := (exists_special_p_and_q (splitHalf C true).toCombinatorialDessin).2.2
      have h2f := (exists_special_p_and_q (splitHalf C false).toCombinatorialDessin).2.2
      have hv_le : (@ite ℕ (isSpecH H (H.G.vertexOf (H.G.edgeRev C.e)))
          (Classical.propDecidable _) 1 0) ≤ 1 := by
        classical split_ifs <;> omega
      simp only [hsp_u, ↓reduceIte, add_zero] at hsum
      change _ + _ = Γ.specialVertices.card + _ at hsum
      omega

end Papers.arxiv_2409_01651
