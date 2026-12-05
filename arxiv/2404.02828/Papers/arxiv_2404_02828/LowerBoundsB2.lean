module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "A camel with a less
   strict diet", arXiv:2404.02828 (v1), https://arxiv.org/abs/2404.02828v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02828.LowerBoundsB2Core

/-!
# Section 3 (`B = 2`): Stepping Lemmas and Optimal Round-Trip Bounds (Lemma 3.4, Thms 3.5–3.6)

This module formalizes the $B = 2$ lower bounds and exact round-trip theorems in Section 3 of
Michiel de Bondt, *"A camel with a less strict diet"*, `arXiv:2404.02828v1`:

* **Lemma 3.4** (`b2_step_round_trip`, `b2_frac_step_round_trip_le`,
  `b2_frac_step_round_trip_ge`): Stepping and fractional stepping lower bounds for $B = 2$.
* **Theorem 3.5** (`round_trip_b2_upper_bound`, `round_trip_b2_lower_bound`,
  `round_trip_b2_exact_le4`, `round_trip_b2_exact_pow_two`, `round_trip_b2_not_attained_4_to_8`,
  `round_trip_b2_exact_4_to_6`, `round_trip_b2_exact_6_to_8`): Complete characterization of
  $B = 2$ round-trip penetration distances.
* **Theorem 3.6** (`round_trip_b2_uncounted_upper_bound`, `round_trip_b2_uncounted_attained`):
  Exact distance $p_2^{-1}(N)$ when remaining stomach fuel at $0$ is not counted.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Eliminating leftward banana transport for `B = 2` -/

private def B2NoLeftCarry {a b : CamelState} : CamelTrace 2 a b → Prop
  | .nil _ => True
  | .cons (s₁ := s₁) (s₂ := s₂) _ tr => (s₂.pos < s₁.pos → s₁.back = 0) ∧ B2NoLeftCarry tr

@[simp] private lemma b2NoLeftCarry_nil (s : CamelState) : B2NoLeftCarry (.nil s) := trivial
@[simp] private lemma b2NoLeftCarry_cons {a b c : CamelState} (h : CamelStep 2 a b)
    (tr : CamelTrace 2 b c) :
    B2NoLeftCarry (.cons h tr) ↔ (b.pos < a.pos → a.back = 0) ∧ B2NoLeftCarry tr := Iff.rfl

private lemma b2NoLeftCarry_append {a b c : CamelState} {t₁ : CamelTrace 2 a b}
    {t₂ : CamelTrace 2 b c} (h₁ : B2NoLeftCarry t₁) (h₂ : B2NoLeftCarry t₂) :
    B2NoLeftCarry (t₁.append t₂) := by
  induction t₁ with | nil _ => exact h₂ | cons _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩
private lemma b2NoLeftCarry_cast_start {a a' b : CamelState} (h : a = a')
    {t : CamelTrace 2 a b} (ht : B2NoLeftCarry t) : B2NoLeftCarry (h ▸ t) := by subst h; exact ht
private lemma b2NoLeftCarry_cast_end {a b b' : CamelState} (h : b = b')
    {t : CamelTrace 2 a b} (ht : B2NoLeftCarry t) : B2NoLeftCarry (h ▸ t) := by subst h; exact ht

private noncomputable def b2StocksProj (π : ℝ × ℝ → ℝ) (m : List (ℝ × ℝ)) : ℝ →₀ ℕ :=
  (m.map (fun p ↦ Finsupp.single (π p) 1)).sum
@[simp] private lemma b2StocksProj_nil (π : ℝ × ℝ → ℝ) : b2StocksProj π [] = 0 := rfl
@[simp] private lemma b2StocksProj_cons (π : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (m : List (ℝ × ℝ)) :
    b2StocksProj π (p :: m) = Finsupp.single (π p) 1 + b2StocksProj π m := rfl
private lemma b2StocksProj_append (π : ℝ × ℝ → ℝ) (m₁ m₂ : List (ℝ × ℝ)) :
    b2StocksProj π (m₁ ++ m₂) = b2StocksProj π m₁ + b2StocksProj π m₂ := by
  induction m₁ with | nil => simp | cons _ _ ih => simp [ih, add_assoc]
private lemma b2StocksProj_replicate (π : ℝ × ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) :
    b2StocksProj π (List.replicate k p) = Finsupp.single (π p) k := by
  induction k with | zero => simp | succ k ih =>
    rw [List.replicate_succ, b2StocksProj_cons, ih, ← Finsupp.single_add]; congr 1; omega
private lemma b2StocksProj_eq_single {π : ℝ × ℝ → ℝ} {m : List (ℝ × ℝ)} {c : ℝ}
    (h : ∀ p ∈ m, π p = c) : b2StocksProj π m = Finsupp.single c m.length := by
  induction m with | nil => simp | cons p ps ih =>
    rw [b2StocksProj_cons, h p (List.mem_cons_self ..), ih (fun q hq ↦ h q
      (List.mem_cons_of_mem _ hq)), ← Finsupp.single_add, List.length_cons, add_comm 1 ps.length]
private lemma b2StocksProj_map_pair (L : List ℝ) (y : ℝ) :
    b2StocksProj Prod.fst (L.map (fun a ↦ (a, y))) = (L.map (fun a ↦ Finsupp.single a 1)).sum ∧
    b2StocksProj Prod.snd (L.map (fun a ↦ (a, y))) = Finsupp.single y L.length := by
  induction L with | nil => simp | cons a L ih => exact ⟨by simp [ih.1], by simp only
    [List.map_cons, b2StocksProj_cons, ih.2, List.length_cons, ← Finsupp.single_add, add_comm]⟩
private lemma b2_list_partition_sum (L : List ℝ) (p : ℝ) :
    (L.map (fun a ↦ Finsupp.single a 1)).sum =
      ((L.filter (fun a ↦ decide (a ≤ p))).map (fun a ↦ Finsupp.single a 1)).sum +
      ((L.filter (fun a ↦ decide (p < a))).map (fun a ↦ Finsupp.single a 1)).sum ∧
    L.length = (L.filter (fun a ↦ decide (a ≤ p))).length +
      (L.filter (fun a ↦ decide (p < a))).length := by
  induction L with | nil => simp | cons a L ih =>
    rcases le_or_gt a p with ha | ha <;> [
      (rw [List.filter_cons_of_pos (by simpa using ha),
        List.filter_cons_of_neg (by simpa using not_lt.mpr ha)]);
      (rw [List.filter_cons_of_neg (by simpa using not_le.mpr ha),
        List.filter_cons_of_pos (by simpa using ha)])] <;>
    · simp only [List.map_cons, List.sum_cons, List.length_cons, ih.1, ih.2]
      exact ⟨by ext y; simp; ring, by omega⟩

private noncomputable def b2ExtractSnd (x' : ℝ) : ℕ → List (ℝ × ℝ) → List ℝ × List (ℝ × ℝ)
  | 0, m => ([], m) | _ + 1, [] => ([], [])
  | k + 1, p :: m => if p.2 = x' then let r := b2ExtractSnd x' k m; (p.1 :: r.1, r.2)
    else let r := b2ExtractSnd x' (k + 1) m; (r.1, p :: r.2)

private lemma b2ExtractSnd_spec (x' : ℝ) (k : ℕ) (m : List (ℝ × ℝ)) :
    let r := b2ExtractSnd x' k m
    r.1.length ≤ k ∧ (∀ a ∈ r.1, (a, x') ∈ m) ∧ (∀ p ∈ r.2, p ∈ m) ∧
    b2StocksProj Prod.fst m = (r.1.map (fun a ↦ Finsupp.single a 1)).sum +
      b2StocksProj Prod.fst r.2 ∧
    b2StocksProj Prod.snd m = Finsupp.single x' r.1.length + b2StocksProj Prod.snd r.2 ∧
    (r.1.length < k → (b2StocksProj Prod.snd r.2) x' = 0) := by
  induction k generalizing m with | zero => simp [b2ExtractSnd] | succ k ih =>
    induction m with | nil => simp [b2ExtractSnd] | cons p m ihm =>
      simp only [b2ExtractSnd]; split_ifs with hp
      · rcases ih m with ⟨hlen, hm1, hm2, hf, hs, hlt⟩
        refine ⟨by simp; omega, fun a ha ↦ (List.mem_cons.mp ha).elim
          (· ▸ hp ▸ List.mem_cons_self ..) (fun h ↦ List.mem_cons_of_mem _ (hm1 a h)),
          fun q hq ↦ List.mem_cons_of_mem _ (hm2 q hq),
          by simp only [b2StocksProj_cons, List.map_cons, List.sum_cons, hf]; ext y; simp; ring,
          ?_, fun h ↦ hlt (by simp at h; omega)⟩
        simp only [b2StocksProj_cons, hp, List.length_cons, hs]; ext y
        simp only [Finsupp.coe_add, Pi.add_apply]
        by_cases hy : y = x' <;> [ (subst hy; simp; omega); simp [hy] ]
      · rcases ihm with ⟨hlen, hm1, hm2, hf, hs, hlt⟩
        exact ⟨hlen, fun a ha ↦ List.mem_cons_of_mem _ (hm1 a ha), fun q hq ↦
          (List.mem_cons.mp hq).elim (· ▸ List.mem_cons_self ..) (fun h ↦ List.mem_cons_of_mem _
            (hm2 q h)), by simp only [b2StocksProj_cons, hf]; ext y; simp; ring,
          by simp only [b2StocksProj_cons, hs]; ext y; simp; ring,
          fun h ↦ by simp [b2StocksProj_cons, hlt h, Finsupp.single_eq_of_ne (Ne.symm hp)]⟩

private lemma b2_walk_drop_sorted {p x' st : ℝ} {bk : ℕ} {stk : ℝ →₀ ℕ}
    (hp0 : 0 ≤ p) (hpx : p ≤ x') (hd : |x' - p| ≤ st) :
    ∀ (as : List ℝ), as.Pairwise (· ≤ ·) → (∀ a ∈ as, p ≤ a ∧ a ≤ x') →
      ∃ (t : CamelTrace 2 { pos := p, stomach := st, back := bk + as.length, stocks := stk }
          { pos := x', stomach := st - |x' - p|, back := bk,
            stocks := stk + (as.map (fun a ↦ Finsupp.single a 1)).sum }),
        B2NoLeftCarry t := by
  intro as; induction as generalizing p st stk with
  | nil =>
    intro _ _; let s₀ := CamelState.mk p st bk stk
    exact ⟨.cons ((by ext <;> simp [s₀] : { s₀ with pos := x', stomach := s₀.stomach -
      |x' - s₀.pos| } = CamelState.mk x' (st - |x' - p|) bk (stk + 0)) ▸ .walk s₀ x'
      (by linarith) hd) (.nil _), (b2NoLeftCarry_cons _ _).mpr ⟨fun h ↦ absurd hpx
      (not_le_of_gt h), trivial⟩⟩
  | cons a tl ih =>
    intro hpw has; rcases has a (by simp) with ⟨hpa, hax⟩
    have hdx : |x' - p| = x' - p := abs_of_nonneg (by linarith)
    have hd1 : |a - p| ≤ st := by rw [abs_of_nonneg (by linarith)]; linarith
    have hd2 : |x' - a| ≤ st - |a - p| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    rcases ih (by linarith) hax hd2 hpw.tail (fun b hb ↦
        ⟨List.rel_of_pairwise_cons hpw hb, (has b (by simp [hb])).2⟩) with ⟨t₂, hno₂⟩
    let s₀ := CamelState.mk p st (bk + (tl.length + 1)) stk
    let s₁ := CamelState.mk a (s₀.stomach - |a - s₀.pos|) s₀.back s₀.stocks
    let s₂ := CamelState.mk s₁.pos s₁.stomach (s₁.back - 1) (s₁.stocks + Finsupp.single s₁.pos 1)
    have hs₂ : s₂ = CamelState.mk a (st - |a - p|) (bk + tl.length)
        (stk + Finsupp.single a 1) := by ext <;> simp [s₂, s₁, s₀]
    have hf : CamelState.mk x' ((st - |a - p|) - |x' - a|) bk ((stk + Finsupp.single a 1) +
        (tl.map (fun a ↦ Finsupp.single a 1)).sum) = CamelState.mk x' (st - |x' - p|) bk
        (stk + ((a :: tl).map (fun a ↦ Finsupp.single a 1)).sum) := by
      ext <;> [rfl; (rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), hdx]; ring);
        rfl; simp [add_assoc]]
    refine ⟨.cons (.walk s₀ a (by linarith) hd1) (.cons (.drop s₁ 1 (by dsimp [s₁, s₀]; omega))
      (hf ▸ (hs₂ ▸ t₂))), (b2NoLeftCarry_cons _ _).mpr ⟨fun h ↦ False.elim (by
        dsimp [s₀] at h; linarith), (b2NoLeftCarry_cons _ _).mpr ⟨fun h ↦ False.elim (by
        dsimp [s₁] at h; linarith), b2NoLeftCarry_cast_end hf (b2NoLeftCarry_cast_start hs₂
        hno₂)⟩⟩⟩

private lemma b2_walk_drop_right {p x' st : ℝ} {bk : ℕ} {stk : ℝ →₀ ℕ}
    (hp0 : 0 ≤ p) (hpx : p ≤ x') (hd : |x' - p| ≤ st) (as : List ℝ) (hlen : as.length ≤ 2)
    (has : ∀ a ∈ as, p ≤ a ∧ a ≤ x') :
    ∃ (t : CamelTrace 2 { pos := p, stomach := st, back := bk + as.length, stocks := stk }
        { pos := x', stomach := st - |x' - p|, back := bk,
          stocks := stk + (as.map (fun a ↦ Finsupp.single a 1)).sum }), B2NoLeftCarry t := by
  match as with
  | [] => exact b2_walk_drop_sorted hp0 hpx hd [] .nil has
  | [a] => exact b2_walk_drop_sorted hp0 hpx hd [a] (List.pairwise_singleton ..) has
  | [a, b] =>
    rcases le_total a b with hab | hba
    · exact b2_walk_drop_sorted hp0 hpx hd [a, b] (by simp [hab]) has
    · have hfin : CamelState.mk x' (st - |x' - p|) bk (stk + ([b, a].map (fun c ↦
          Finsupp.single c 1)).sum) = CamelState.mk x' (st - |x' - p|) bk (stk + ([a, b].map
          (fun c ↦ Finsupp.single c 1)).sum) := by ext <;> simp [add_comm (Finsupp.single b 1)]
      rcases b2_walk_drop_sorted (bk := bk) (stk := stk) hp0 hpx hd [b, a] (by simp [hba])
        (fun c hc ↦ has c (by simpa [or_comm] using hc)) with ⟨t, hno⟩
      exact ⟨hfin ▸ t, b2NoLeftCarry_cast_end hfin hno⟩
  | _ :: _ :: _ :: _ => simp at hlen

private lemma b2_exists_diagList (f : ℝ →₀ ℕ) (hf : ∀ x ∈ f.support, 0 ≤ x) :
    ∃ m : List (ℝ × ℝ), (∀ p ∈ m, 0 ≤ p.1 ∧ p.1 ≤ p.2) ∧
      b2StocksProj Prod.fst m = f ∧ b2StocksProj Prod.snd m = f := by
  induction f using Finsupp.induction with
  | zero => exact ⟨[], by simp, rfl, rfl⟩
  | single_add a b f _ _ ih =>
    have ha0 : 0 ≤ a := hf a (by simp [Finsupp.mem_support_iff]; omega)
    rcases ih (fun x hx ↦ hf x (by
        rw [Finsupp.mem_support_iff] at hx ⊢; simp only [Finsupp.coe_add, Pi.add_apply]; omega))
      with ⟨m, hm, hfst, hsnd⟩
    exact ⟨List.replicate b (a, a) ++ m, fun p hp ↦ (List.mem_append.mp hp).elim
        (fun h1 ↦ (List.mem_replicate.mp h1).2 ▸ ⟨ha0, le_rfl⟩) (hm p),
      by rw [b2StocksProj_append, b2StocksProj_replicate, hfst],
      by rw [b2StocksProj_append, b2StocksProj_replicate, hsnd]⟩

private def B2LeMovedLeft (s s' : CamelState) : Prop :=
  s'.pos = s.pos ∧ s'.stomach = s.stomach ∧ s'.back ≤ s.back ∧
  ∃ m : List (ℝ × ℝ), (∀ p ∈ m, 0 ≤ p.1 ∧ p.1 ≤ p.2) ∧ b2StocksProj Prod.fst m = s'.stocks ∧
    b2StocksProj Prod.snd m ≤ s.stocks + Finsupp.single s.pos (s.back - s'.back)

private lemma b2_extract_rem_le {x' : ℝ} {k : ℕ} {m : List (ℝ × ℝ)} {stk : ℝ →₀ ℕ}
    (hsnd : b2StocksProj Prod.snd m ≤ stk + Finsupp.single x' k) :
    b2StocksProj Prod.snd (b2ExtractSnd x' k m).2 ≤ stk := by
  have hsp := b2ExtractSnd_spec x' k m; intro y; have hy := hsnd y; rw [hsp.2.2.2.2.1] at hy
  simp only [Finsupp.coe_add, Pi.add_apply] at hy; by_cases hyx : y = x'
  · subst hyx; by_cases hlt : (b2ExtractSnd y k m).1.length < k
    · rw [hsp.2.2.2.2.2 hlt]; exact Nat.zero_le _
    · rw [show (b2ExtractSnd y k m).1.length = k by have := hsp.1; omega] at hy; simp at hy; omega
  · simpa [hyx] using hy

private lemma b2_add_sub_cancel (f g : ℝ →₀ ℕ) : (f + g) - g = f := by ext y; simp

private lemma b2ElimLeftCarry_aux {s₁ s₃ : CamelState} (hv : s₁.Valid 2)
    (t : CamelTrace 2 s₁ s₃) :
    ∃ (s₁' s₃' : CamelState) (t' : CamelTrace 2 s₁' s₃'),
      B2LeMovedLeft s₁ s₁' ∧ s₃'.pos = s₃.pos ∧ s₃'.stomach = s₃.stomach ∧
      B2NoLeftCarry t' ∧ t.maxPos ≤ t'.maxPos := by
  induction t with
  | nil s =>
    rcases b2_exists_diagList s.stocks hv.2.2.2.2 with ⟨m, h1, h2, h3⟩
    exact ⟨s, s, .nil s, ⟨rfl, rfl, le_rfl, m, h1, h2, by simp [h3]⟩, rfl, rfl, trivial, le_rfl⟩
  | @cons s₁ s₂ s₃ h tr ih =>
    rcases ih (h.valid hv) with
      ⟨s₂', s₃', tr', ⟨hp2, hst2, hbk2, m₂, hm2, hfst2, hsnd2⟩, h3p, h3st, hno2, hmax2⟩
    have hmax_s : ∀ {a : CamelState} (t' : CamelTrace 2 a s₃'),
        a.pos = s₁.pos → tr.maxPos ≤ t'.maxPos → max s₁.pos tr.maxPos ≤ t'.maxPos :=
      fun t' ha hm ↦ max_le (ha ▸ t'.left_le_maxPos) hm
    cases h with
    | drop _ _ =>
      refine ⟨s₂', s₃', tr', ⟨hp2, hst2, by dsimp at hbk2; omega, m₂, hm2, hfst2, fun y ↦ ?_⟩,
        h3p, h3st, hno2, hmax_s tr' hp2 hmax2⟩
      have hy := hsnd2 y; simp only [Finsupp.coe_add, Pi.add_apply] at hy ⊢
      by_cases hy0 : y = s₁.pos <;>
        [ (subst hy0; simp at hy ⊢; dsimp at hbk2; omega); simpa [hy0] using hy ]
    | pickUp k _ hs =>
      by_cases hle : s₂'.back ≤ s₁.back
      · refine ⟨s₂', s₃', tr', ⟨hp2, hst2, hle, m₂, hm2, hfst2, le_trans hsnd2 fun y ↦ ?_⟩,
          h3p, h3st, hno2, hmax_s tr' hp2 hmax2⟩
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hy : y = s₁.pos <;>
          [ (subst hy; have := hs; dsimp at hbk2; simp; omega); simp [hy] ]
      · push Not at hle; let d := s₂'.back - s₁.back
        let s₁' :=
          CamelState.mk s₂'.pos s₂'.stomach s₁.back (s₂'.stocks + Finsupp.single s₁.pos d)
        have hfin : CamelState.mk s₁'.pos s₁'.stomach (s₁'.back + d)
            (s₁'.stocks - Finsupp.single s₁'.pos d) = s₂' := by
          ext <;> [rfl; rfl; (dsimp [s₁']; omega);
            simp [s₁', hp2, b2_add_sub_cancel s₂'.stocks (Finsupp.single s₁.pos d)]]
        let t' : CamelTrace 2 s₁' s₃' := .cons (hfin ▸ .pickUp s₁' d (by
          dsimp [s₁']; dsimp at hbk2; omega) (by
          simp only [s₁', hp2, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega)) tr'
        refine ⟨s₁', s₃', t', ⟨hp2, hst2, le_rfl, List.replicate d (s₁.pos, s₁.pos) ++ m₂,
          fun p hp ↦ (List.mem_append.mp hp).elim
            (fun h1 ↦ (List.mem_replicate.mp h1).2 ▸ ⟨hv.1, le_rfl⟩) (hm2 p),
          by rw [b2StocksProj_append, b2StocksProj_replicate, hfst2, add_comm], fun y ↦ ?_⟩,
          h3p, h3st, (b2NoLeftCarry_cons _ _).mpr ⟨fun hlt ↦ False.elim (by
            dsimp [s₁'] at hlt; linarith), hno2⟩,
          hmax_s t' hp2 (le_trans hmax2 (by simp [t', CamelTrace.maxPos_cons]))⟩
        have hy := hsnd2 y; simp only [b2StocksProj_append, b2StocksProj_replicate,
          Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hy ⊢
        by_cases hy0 : y = s₁.pos <;>
          [ (subst hy0; have := hs; dsimp at hbk2; simp at hy ⊢; omega);
            (simp [hy0] at hy ⊢; omega) ]
    | eatFromBack hst _ =>
      let s₁' := CamelState.mk s₂'.pos s₁.stomach (s₂'.back + 1) s₂'.stocks
      have hfin : { s₁' with back := s₁'.back - 1, stomach := s₁'.stomach + 1 } = s₂' := by
        ext <;> simp [s₁', hst2]
      let t' : CamelTrace 2 s₁' s₃' :=
        .cons (hfin ▸ .eatFromBack s₁' hst (by dsimp [s₁']; omega)) tr'
      refine ⟨s₁', s₃', t', ⟨hp2, rfl, by dsimp [s₁'] at hbk2 ⊢; omega, m₂, hm2, hfst2,
          by simpa [s₁', show s₁.back - (s₂'.back + 1) = s₁.back - 1 - s₂'.back by omega]
            using hsnd2⟩, h3p, h3st, (b2NoLeftCarry_cons _ _).mpr ⟨fun hlt ↦ False.elim (by
          dsimp [s₁'] at hlt; linarith), hno2⟩,
        hmax_s t' hp2 (le_trans hmax2 (by simp [t', CamelTrace.maxPos_cons]))⟩
    | eatFromStock hst hs =>
      let s₁' := CamelState.mk s₂'.pos s₁.stomach s₂'.back (s₂'.stocks + Finsupp.single s₁.pos 1)
      have hfin : CamelState.mk s₁'.pos (s₁'.stomach + 1) s₁'.back
          (s₁'.stocks - Finsupp.single s₁'.pos 1) = s₂' := by
        ext <;> [rfl; exact hst2.symm; rfl;
          simp [s₁', hp2, b2_add_sub_cancel s₂'.stocks (Finsupp.single s₁.pos 1)]]
      let t' : CamelTrace 2 s₁' s₃' := .cons (hfin ▸ .eatFromStock s₁' hst (by
        simp only [s₁', hp2, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega)) tr'
      refine ⟨s₁', s₃', t', ⟨hp2, rfl, hbk2, (s₁.pos, s₁.pos) :: m₂, fun p hp ↦
          (List.mem_cons.mp hp).elim (· ▸ ⟨hv.1, le_rfl⟩) (hm2 p),
          by rw [b2StocksProj_cons, hfst2, add_comm], fun y ↦ ?_⟩, h3p, h3st,
        (b2NoLeftCarry_cons _ _).mpr
          ⟨fun hlt ↦ False.elim (by dsimp [s₁'] at hlt; linarith), hno2⟩,
        hmax_s t' hp2 (le_trans hmax2 (by simp [t', CamelTrace.maxPos_cons]))⟩
      have hy := hsnd2 y; simp only [b2StocksProj_cons, Finsupp.coe_add, Finsupp.coe_tsub,
        Pi.add_apply, Pi.sub_apply] at hy ⊢
      by_cases hy0 : y = s₁.pos <;>
        [ (subst hy0; have := hs; dsimp [s₁']; simp at hy ⊢; omega); simpa [hy0] using hy ]
    | walk x' hx' hd =>
      let r := b2ExtractSnd x' (s₁.back - s₂'.back) m₂
      have hsp := b2ExtractSnd_spec x' (s₁.back - s₂'.back) m₂
      have hrem_le : b2StocksProj Prod.snd r.2 ≤ s₁.stocks :=
        b2_extract_rem_le (by simpa using hsnd2)
      rcases le_or_gt x' s₁.pos with hle | hgt
      · let d := s₂'.back
        let s₁' := CamelState.mk s₁.pos s₁.stomach 0 (s₂'.stocks + Finsupp.single x' d)
        let s_mid := CamelState.mk x' (s₁'.stomach - |x' - s₁'.pos|) 0 s₁'.stocks
        have hfin : CamelState.mk s_mid.pos s_mid.stomach (s_mid.back + d)
            (s_mid.stocks - Finsupp.single s_mid.pos d) = s₂' := by
          ext <;> [exact hp2.symm; exact hst2.symm; simp [s_mid, d];
            simp [s_mid, s₁', b2_add_sub_cancel s₂'.stocks (Finsupp.single x' d)]]
        have := hv.2.2.2.1; dsimp at hbk2
        have hsd : d ≤ s_mid.stocks s_mid.pos := by
          simp only [s_mid, s₁', Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
        let t' : CamelTrace 2 s₁' s₃' := .cons (.walk s₁' x' hx' hd)
          (.cons (hfin ▸ .pickUp s_mid d (by simp [s_mid, d]; omega) hsd) tr')
        let m₁ := r.1.map (fun a ↦ (a, s₁.pos)) ++ List.replicate d (x', s₁.pos) ++ r.2
        refine ⟨s₁', s₃', t', ⟨rfl, rfl, Nat.zero_le _, m₁, fun p hp ↦ ?_, ?_, fun y ↦ ?_⟩,
          h3p, h3st, (b2NoLeftCarry_cons _ _).mpr ⟨fun _ ↦ rfl, (b2NoLeftCarry_cons _ _).mpr
            ⟨fun hlt ↦ False.elim (by
                dsimp [s_mid] at hlt; rw [hp2] at hlt; exact lt_irrefl _ hlt),
              hno2⟩⟩, hmax_s t' rfl (le_trans hmax2 (by simp [t', CamelTrace.maxPos_cons]))⟩
        · simp only [m₁, List.mem_append, List.mem_map, List.mem_replicate] at hp
          rcases hp with (⟨a, ha, rfl⟩ | ⟨_, rfl⟩) | hp2'
          · exact ⟨(hm2 _ (hsp.2.1 a ha)).1, le_trans (hm2 _ (hsp.2.1 a ha)).2 hle⟩
          · exact ⟨hx', hle⟩
          · exact hm2 p (hsp.2.2.1 p hp2')
        · simp only [m₁, b2StocksProj_append, (b2StocksProj_map_pair r.1 s₁.pos).1,
            b2StocksProj_replicate, s₁']; rw [← hfst2, hsp.2.2.2.1]; ext y; simp; ring
        · have hy := hrem_le y; have := hsp.1
          simp only [m₁, b2StocksProj_append, (b2StocksProj_map_pair r.1 s₁.pos).2,
            b2StocksProj_replicate, Finsupp.coe_add, Pi.add_apply] at hy ⊢
          by_cases hy1 : y = s₁.pos <;>
            [ (subst hy1; simp only [Finsupp.single_eq_same]; dsimp only [d, r, s₁'] at *; omega);
              (simp [hy1] at hy ⊢; omega) ]
      · let as_lo := r.1.filter (fun a ↦ decide (a ≤ s₁.pos))
        let as_hi := r.1.filter (fun a ↦ decide (s₁.pos < a))
        have hpart := b2_list_partition_sum r.1 s₁.pos
        have := hv.2.2.2.1; have := hsp.1; dsimp at hbk2; have := hpart.2
        let stk₁ := (as_lo.map (fun a ↦ Finsupp.single a 1)).sum + b2StocksProj Prod.fst r.2
        have hstk_eq : stk₁ + (as_hi.map (fun a ↦ Finsupp.single a 1)).sum = s₂'.stocks := by
          dsimp [stk₁, as_lo, as_hi]; rw [← hfst2, hsp.2.2.2.1, hpart.1]; ext y; simp; ring
        rcases b2_walk_drop_right (bk := s₂'.back) (stk := stk₁) hv.1 hgt.le hd as_hi
            (by dsimp only [as_lo, as_hi, r] at *; omega) (fun a ha ↦ by
              have ha' := List.mem_filter.mp ha
              exact ⟨(of_decide_eq_true ha'.2).le, (hm2 (a, x') (hsp.2.1 a ha'.1)).2⟩)
          with ⟨t_walk, hno_w⟩
        have hfin : CamelState.mk x' (s₁.stomach - |x' - s₁.pos|) s₂'.back
            (stk₁ + (as_hi.map (fun a ↦ Finsupp.single a 1)).sum) = s₂' := by
          ext <;> [exact hp2.symm; exact hst2.symm; rfl; exact DFunLike.congr_fun hstk_eq _]
        let s₁' := CamelState.mk s₁.pos s₁.stomach (s₂'.back + as_hi.length) stk₁
        let t' : CamelTrace 2 s₁' s₃' := (hfin ▸ t_walk).append tr'
        let m₁ := as_lo.map (fun a ↦ (a, s₁.pos)) ++ r.2
        refine ⟨s₁', s₃', t', ⟨rfl, rfl, by
            dsimp [s₁']; dsimp only [as_lo, as_hi, r] at *; omega, m₁, fun p hp ↦ ?_,
            by simp [m₁, b2StocksProj_append, (b2StocksProj_map_pair as_lo s₁.pos).1, s₁', stk₁],
            fun y ↦ ?_⟩, h3p, h3st, b2NoLeftCarry_append (b2NoLeftCarry_cast_end hfin hno_w) hno2,
          hmax_s t' rfl
            (le_trans hmax2 (by rw [CamelTrace.maxPos_append]; exact le_max_right _ _))⟩
        · simp only [m₁, List.mem_append, List.mem_map] at hp
          rcases hp with ⟨a, ha, rfl⟩ | hp2'
          · have ha' := List.mem_filter.mp ha
            exact ⟨(hm2 _ (hsp.2.1 a ha'.1)).1, of_decide_eq_true ha'.2⟩
          · exact hm2 p (hsp.2.2.1 p hp2')
        · have hy := hrem_le y; simp only [m₁, b2StocksProj_append,
            (b2StocksProj_map_pair as_lo s₁.pos).2, Finsupp.coe_add, Pi.add_apply] at hy ⊢
          by_cases hy1 : y = s₁.pos <;>
            [ (subst hy1; simp only [Finsupp.single_eq_same]
               dsimp only [as_lo, as_hi, r, s₁'] at *; omega); (simp [hy1] at hy ⊢; omega) ]

private lemma b2_addStocks_trace {s₁ s₂ : CamelState} (extra : ℝ →₀ ℕ) (t : CamelTrace 2 s₁ s₂)
    (hno : B2NoLeftCarry t) :
    ∃ t' : CamelTrace 2 { s₁ with stocks := s₁.stocks + extra }
        { s₂ with stocks := s₂.stocks + extra }, B2NoLeftCarry t' ∧ t'.maxPos = t.maxPos := by
  induction t with | nil _ => exact ⟨.nil _, trivial, rfl⟩ | @cons s₁ _ _ h tr ih =>
    rcases ih hno.2 with ⟨tr', hno', hmax'⟩
    have hs (p : ℝ) (k : ℕ) (hk : k ≤ s₁.stocks p) :
        (s₁.stocks + extra) - Finsupp.single p k = (s₁.stocks - Finsupp.single p k) + extra := by
      ext y; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hy : y = p <;> [ (subst hy; simp; omega); simp [hy] ]
    cases h with
    | drop k hk => exact ⟨.cons ((by ext <;> simp [add_comm, add_left_comm] : CamelState.mk s₁.pos
        s₁.stomach (s₁.back - k) ((s₁.stocks + extra) + Finsupp.single s₁.pos k) = CamelState.mk
        s₁.pos s₁.stomach (s₁.back - k) ((s₁.stocks + Finsupp.single s₁.pos k) + extra)) ▸
        .drop _ k hk) tr', (b2NoLeftCarry_cons _ _).mpr ⟨hno.1, hno'⟩, by simp [hmax']⟩
    | pickUp k hk hs' => exact ⟨.cons ((by ext <;> simp [hs _ _ hs'] : CamelState.mk s₁.pos
        s₁.stomach (s₁.back + k) ((s₁.stocks + extra) - Finsupp.single s₁.pos k) = CamelState.mk
        s₁.pos s₁.stomach (s₁.back + k) ((s₁.stocks - Finsupp.single s₁.pos k) + extra)) ▸
        .pickUp _ k hk (by simp; omega)) tr',
        (b2NoLeftCarry_cons _ _).mpr ⟨hno.1, hno'⟩, by simp [hmax']⟩
    | eatFromBack hst hb => exact ⟨.cons (.eatFromBack _ hst hb) tr',
        (b2NoLeftCarry_cons _ _).mpr ⟨hno.1, hno'⟩, by simp [hmax']⟩
    | eatFromStock hst hs' => exact ⟨.cons ((by ext <;> simp [hs _ _ hs'] : CamelState.mk s₁.pos
        (s₁.stomach + 1) s₁.back ((s₁.stocks + extra) - Finsupp.single s₁.pos 1) = CamelState.mk
        s₁.pos (s₁.stomach + 1) s₁.back ((s₁.stocks - Finsupp.single s₁.pos 1) + extra)) ▸
        .eatFromStock _ hst (by simp; omega)) tr',
        (b2NoLeftCarry_cons _ _).mpr ⟨hno.1, hno'⟩, by simp [hmax']⟩
    | walk x' hx' hd => exact ⟨.cons (.walk _ x' hx' hd) tr',
        (b2NoLeftCarry_cons _ _).mpr ⟨hno.1, hno'⟩, by simp [hmax']⟩

private lemma b2StocksProj_pos_of_mem (π : ℝ × ℝ → ℝ) {m : List (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ m) : 1 ≤ (b2StocksProj π m) (π p) := by
  induction m with | nil => simp at hp | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hq <;>
      simp only [b2StocksProj_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] <;>
      [ omega; (have := ih hq; omega) ]

private lemma b2ElimLeftCarry {n : ℕ} {s : CamelState}
    (t : CamelTrace 2 (initialState (2 * n : ℕ)) s) (hs_pos : s.pos = 0) :
    ∃ (s' : CamelState) (t' : CamelTrace 2 (initialState (2 * n : ℕ)) s'),
      s'.pos = 0 ∧ s'.stomach = s.stomach ∧ B2NoLeftCarry t' ∧ t.maxPos ≤ t'.maxPos := by
  rcases b2ElimLeftCarry_aux (initialState_valid 2 (Nat.cast_nonneg _)) t with
    ⟨s₁', s₃', t₁, ⟨hpos, hst, hbk, m, hm_mem, hfst, hsnd⟩, h3p, h3st, hno1, hmax1⟩
  have hbk0 : s₁'.back = 0 := by simp only [initialState_back] at hbk; omega
  have hm_zero : ∀ p ∈ m, p = (0, 0) := fun p hp ↦ by
    have hle := hsnd p.2; simp only [initialState_stocks, initialState_pos, initialState_back,
      hbk0, Nat.sub_zero, Finsupp.coe_add, Pi.add_apply, Nat.floor_natCast] at hle
    have hp2 : p.2 = 0 := by_contra fun hne ↦ by
      have := b2StocksProj_pos_of_mem Prod.snd hp
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_zero] at hle
      simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at hle; omega
    exact Prod.ext (le_antisymm (hp2 ▸ (hm_mem p hp).2) (hm_mem p hp).1) hp2
  have hfst_eq := b2StocksProj_eq_single (π := Prod.fst) (c := 0) fun p hp ↦ by rw [hm_zero p hp]
  have hsnd_eq := b2StocksProj_eq_single (π := Prod.snd) (c := 0) fun p hp ↦ by rw [hm_zero p hp]
  have hm_len : m.length ≤ 2 * n := by
    have hle := hsnd 0; rw [hsnd_eq] at hle; simp only [initialState_stocks, initialState_pos,
      initialState_back, hbk0, Nat.sub_zero, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.floor_natCast] at hle; omega
  let extra : ℝ →₀ ℕ := Finsupp.single 0 (2 * n - m.length)
  have hstart_eq :
      { s₁' with stocks := s₁'.stocks + extra } = initialState ((2 * n : ℕ) : ℝ) := by
    ext y <;> [exact hpos; exact hst; exact hbk0;
      (simp only [← hfst, hfst_eq, extra, initialState_stocks, Nat.floor_natCast,
        Finsupp.coe_add, Pi.add_apply]
       by_cases hy : y = 0 <;> [ (subst hy; simp; omega); simp [hy] ])]
  rcases b2_addStocks_trace extra t₁ hno1 with ⟨t_add, hno_add, hmax_add⟩
  have hmax_cast : ∀ {a b c : CamelState} (h : a = b) (tr : CamelTrace 2 a c),
      (h ▸ tr).maxPos = tr.maxPos := fun h _ ↦ by subst h; rfl
  exact ⟨{ s₃' with stocks := s₃'.stocks + extra }, hstart_eq ▸ t_add, h3p.trans hs_pos, h3st,
    b2NoLeftCarry_cast_start hstart_eq hno_add, by rwa [hmax_cast hstart_eq t_add, hmax_add]⟩

/-! ### Greedy monotone leftward return and split at `u` -/

private def B2OnlyEatWalk {a b : CamelState} : CamelTrace 2 a b → Prop
  | .nil _ => True
  | .cons h tr => CamelStep.casesOn (motive := fun _ _ ↦ Prop) h (fun _ _ ↦ False)
      (fun _ _ _ ↦ False) (fun _ _ ↦ False) (fun _ _ ↦ True) (fun _ _ _ ↦ True) ∧ B2OnlyEatWalk tr

private lemma b2OnlyEatWalk_append {a b c : CamelState} {t₁ : CamelTrace 2 a b}
    {t₂ : CamelTrace 2 b c} (h₁ : B2OnlyEatWalk t₁) (h₂ : B2OnlyEatWalk t₂) :
    B2OnlyEatWalk (t₁.append t₂) := by
  induction t₁ with | nil _ => exact h₂ | cons _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private def B2AllEatLe (u : ℝ) {a b : CamelState} : CamelTrace 2 a b → Prop
  | .nil _ => True
  | .cons (s₁ := s₁) h tr => CamelStep.casesOn (motive := fun _ _ ↦ Prop) h (fun _ _ ↦ True)
      (fun _ _ _ ↦ True) (fun _ _ ↦ True) (fun _ _ ↦ s₁.pos ≤ u)
      (fun _ _ _ ↦ True) ∧ B2AllEatLe u tr

private lemma b2AllEatLe_mono {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) {a b : CamelState}
    {t : CamelTrace 2 a b} (ht : B2AllEatLe u₁ t) : B2AllEatLe u₂ t := by
  induction t with | nil _ => trivial | cons h' _ ih =>
    refine ⟨?_, ih ht.2⟩; cases h' <;> first | trivial | exact le_trans ht.1 h

private lemma b2AllEatLe_append {u : ℝ} {a b c : CamelState} {t₁ : CamelTrace 2 a b}
    {t₂ : CamelTrace 2 b c} (h₁ : B2AllEatLe u t₁) (h₂ : B2AllEatLe u t₂) :
    B2AllEatLe u (t₁.append t₂) := by
  induction t₁ with | nil _ => exact h₂ | cons _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private noncomputable def b2BananasLt (y : ℝ) (s : CamelState) : ℕ :=
  (if s.pos < y then s.back else 0) + s.stocks.sum (fun z n ↦ if z < y then n else 0)

private lemma b2_sum_lt_sub_single (f : ℝ →₀ ℕ) (p y : ℝ) (k : ℕ) (hk : k ≤ f p) :
    f.sum (fun z n ↦ if z < y then n else 0) = (f - Finsupp.single p k).sum
      (fun z n ↦ if z < y then n else 0) + if p < y then k else 0 := by
  have hsp : f = (f - Finsupp.single p k) + Finsupp.single p k := by
    ext z; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hz : z = p <;> [ (subst hz; simp [Nat.sub_add_cancel hk]); simp [hz] ]
  conv_lhs => rw [hsp]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]

private lemma b2BananasLt_mono {y : ℝ} {s₁ s₂ : CamelState} {t : CamelTrace 2 s₁ s₂}
    (hno : B2NoLeftCarry t) : b2BananasLt y s₂ ≤ b2BananasLt y s₁ := by
  induction t with
  | nil _ => exact le_rfl
  | @cons a _ _ h _ ih =>
    refine le_trans (ih hno.2) ?_; dsimp [b2BananasLt]
    cases h with
    | drop _ _ =>
      dsimp only
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp),
        Finsupp.sum_single_index (by simp)]; split_ifs <;> omega
    | pickUp k _ hs =>
      dsimp only; rw [b2_sum_lt_sub_single a.stocks a.pos y k hs]; split_ifs <;> omega
    | eatFromBack _ _ => dsimp only; split_ifs <;> omega
    | eatFromStock _ hs =>
      dsimp only; rw [b2_sum_lt_sub_single a.stocks a.pos y 1 hs]; split_ifs <;> omega
    | walk x' _ _ =>
      dsimp only; rcases lt_or_ge x' a.pos with hlt | _
      · simp [hno.1 hlt]
      · by_cases h1 : x' < y <;> by_cases h2 : a.pos < y <;> simp [h1, h2]; linarith

private lemma b2_stocks_eq_of_traceAll_gt {y : ℝ} {a b : CamelState} (t : CamelTrace 2 a b)
    (ht : TraceAll (fun s ↦ y < s.pos) t) : ∀ z ≤ y, b.stocks z = a.stocks z := by
  induction t with
  | nil _ => exact fun _ _ ↦ rfl
  | @cons s₁ _ _ h _ ih =>
    intro z hz; cases ht with | cons _ h1 htr =>
      rw [ih htr z hz]
      have hne : z ≠ s₁.pos := ne_of_lt (lt_of_le_of_lt hz h1); cases h <;> simp [hne]

private lemma b2_stocks_eq_of_traceAll_lt {y₀ : ℝ} {a b : CamelState} (t : CamelTrace 2 a b)
    (ht : TraceAll (fun s ↦ s.pos < y₀) t) : ∀ z, y₀ ≤ z → b.stocks z = a.stocks z := by
  induction t with
  | nil _ => exact fun _ _ ↦ rfl
  | @cons s₁ _ _ h _ ih =>
    intro z hz; cases ht with | cons _ h1 htr =>
      rw [ih htr z hz]
      have hne : z ≠ s₁.pos := ne_of_gt (lt_of_lt_of_le h1 hz); cases h <;> simp [hne]

private lemma b2NoLeftCarry_left_of_append {a b c : CamelState} {t₁ : CamelTrace 2 a b}
    {t₂ : CamelTrace 2 b c} (h : B2NoLeftCarry (t₁.append t₂)) : B2NoLeftCarry t₁ := by
  induction t₁ with | nil _ => trivial | cons _ _ ih => exact ⟨h.1, ih h.2⟩

private lemma b2TraceAll_left_of_append {P : CamelState → Prop} {a b c : CamelState}
    {t₁ : CamelTrace 2 a b} {t₂ : CamelTrace 2 b c} (h : TraceAll P (t₁.append t₂)) :
    TraceAll P t₁ := by
  induction t₁ with
  | nil s => exact .nil s (by simpa using h.start)
  | cons hs _ ih => cases h with | cons _ ha htr => exact .cons hs ha (ih htr)

private lemma b2_split_first_le_ret {y : ℝ} {a b : CamelState} (t : CamelTrace 2 a b)
    (ha : y < a.pos) (hb : b.pos ≤ y) (hno : B2NoLeftCarry t) :
    ∃ (s_last q : CamelState) (t_pre : CamelTrace 2 a s_last) (h_step : CamelStep 2 s_last q)
      (t_tail : CamelTrace 2 q b), (t_pre.append (.cons h_step (.nil q))).append t_tail = t ∧
      TraceAll (fun s ↦ y < s.pos) t_pre ∧ y < s_last.pos ∧ s_last.back = 0 ∧ q.pos ≤ y ∧
      q.back = 0 ∧ B2NoLeftCarry (t_pre.append (.cons h_step (.nil q))) ∧
      (∀ z ≤ y, q.stocks z = a.stocks z) := by
  induction t with | nil _ => linarith | @cons s₁ s₂ _ h tr ih =>
    rcases le_or_gt s₂.pos y with hs₂_le | hs₂_gt
    · have hbk0 : s₁.back = 0 := hno.1 (by linarith)
      exact ⟨s₁, s₂, .nil s₁, h, tr, rfl, .nil s₁ ha, ha, hbk0, hs₂_le,
        (by cases h with | walk _ _ _ => exact hbk0 | _ =>
          exact False.elim (by dsimp at hs₂_le; linarith)),
        ⟨hno.1, trivial⟩, fun z _ ↦ by
          cases h with | walk _ _ _ => rfl | _ => exact False.elim (by dsimp at hs₂_le; linarith)⟩
    · rcases ih hs₂_gt hb hno.2 with
        ⟨s_last, q, t_pre, h_step, t_tail, happ, hall, hlast, hsl_bk, hq, hqbk, hno_pre, hstk⟩
      refine ⟨s_last, q, .cons h t_pre, h_step, t_tail, by simp [happ], .cons h ha hall, hlast,
        hsl_bk, hq, hqbk, ⟨hno.1, hno_pre⟩, fun z hz ↦ ?_⟩
      rw [hstk z hz]
      have hne : z ≠ s₁.pos := ne_of_lt (lt_of_le_of_lt hz ha); cases h <;> simp [hne]

private lemma b2_split_last_ge_aux {y₀ : ℝ} {a q : CamelState} (t : CamelTrace 2 a q)
    (hq : q.pos < y₀) (hno : B2NoLeftCarry t) :
    TraceAll (fun s ↦ s.pos < y₀) t ∨
    ∃ (r r' : CamelState) (t_ar : CamelTrace 2 a r) (hr : CamelStep 2 r r')
      (t' : CamelTrace 2 r' q), t_ar.append (.cons hr t') = t ∧ y₀ ≤ r.pos ∧ r.back = 0 ∧
      B2NoLeftCarry t_ar ∧ TraceAll (fun s ↦ s.pos < y₀) t' ∧ r'.stocks = r.stocks := by
  induction t with | nil s => exact Or.inl (.nil s hq) | @cons s₁ s₂ _ h tr ih =>
    rcases ih hq hno.2 with hall | ⟨r, r', t_ar, hr, t', happ, hr_pos, hr_bk, hno_ar, hall', hst⟩
    · rcases lt_or_ge s₁.pos y₀ with hs₁_lt | hs₁_ge
      · exact Or.inl (.cons h hs₁_lt hall)
      · have hs₂_lt : s₂.pos < y₀ := hall.start
        exact Or.inr ⟨s₁, s₂, .nil s₁, h, tr, rfl, hs₁_ge, hno.1 (by linarith), trivial, hall,
          by cases h with | walk _ _ _ => rfl | _ =>
            exact False.elim (by dsimp at hs₂_lt; linarith)⟩
    · exact Or.inr ⟨r, r', .cons h t_ar, hr, t', by simp [happ], hr_pos, hr_bk, ⟨hno.1, hno_ar⟩,
        hall', hst⟩

private lemma b2_sum_split (f : ℝ →₀ ℕ) (P Q R : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (hdisj : ∀ z, P z ↔ Q z ∨ R z) (hmut : ∀ z, ¬ (Q z ∧ R z)) :
    f.sum (fun z n ↦ if P z then n else 0) =
      f.sum (fun z n ↦ if Q z then n else 0) + f.sum (fun z n ↦ if R z then n else 0) := by
  simp only [Finsupp.sum]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hq : Q z <;> by_cases hr : R z
  · exact False.elim (hmut z ⟨hq, hr⟩)
  · simp [(hdisj z).mpr (Or.inl hq), hq, hr]
  · simp [(hdisj z).mpr (Or.inr hr), hq, hr]
  · simp [show ¬ P z from fun hp ↦ ((hdisj z).mp hp).elim hq hr, hq, hr]

private lemma b2_sum_eq_of_agree (f g : ℝ →₀ ℕ) (P : ℝ → Prop) [DecidablePred P]
    (h : ∀ z, P z → f z = g z) :
    f.sum (fun z n ↦ if P z then n else 0) = g.sum (fun z n ↦ if P z then n else 0) := by
  simp only [Finsupp.sum]; have hs : ∀ (a b : ℝ →₀ ℕ), ∑ z ∈ a.support, (if P z then a z else 0) =
      ∑ z ∈ a.support ∪ b.support, (if P z then a z else 0) := fun a b ↦
    Finset.sum_subset Finset.subset_union_left fun z _ hz ↦ by
      rw [Finsupp.notMem_support_iff.mp hz]; split_ifs <;> rfl
  rw [hs f g, hs g f, Finset.union_comm g.support f.support]
  exact Finset.sum_congr rfl fun z _ ↦ by by_cases hp : P z <;> simp [hp, h]

private lemma b2_sum_peel (f : ℝ →₀ ℕ) (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (p : ℝ) (hp : ∀ z, P z ↔ z = p ∨ Q z) (hnp : ¬ Q p) :
    f.sum (fun z n ↦ if P z then n else 0) = f p + f.sum (fun z n ↦ if Q z then n else 0) := by
  classical
  have hsp := b2_sum_split f P (fun z ↦ z = p) Q hp fun z ⟨h1, h2⟩ ↦ hnp (h1 ▸ h2)
  have hpt : f.sum (fun z n ↦ if z = p then n else 0) = f p := by
    simp only [Finsupp.sum]; rw [Finset.sum_ite_eq' f.support p fun z ↦ f z]
    split_ifs with hm <;> [rfl; exact (Finsupp.notMem_support_iff.mp hm).symm]
  linarith

private lemma b2_burn_stomach {s : CamelState} (hs0 : 0 ≤ s.pos) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδs : δ ≤ s.stomach) :
    ∃ (s' : CamelState) (t : CamelTrace 2 s s'), s'.pos = s.pos ∧ s'.stomach = s.stomach - δ ∧
      s'.back = s.back ∧ s'.stocks = s.stocks ∧ B2OnlyEatWalk t ∧ B2AllEatLe s.pos t := by
  have hd1 : |(s.pos + δ / 2) - s.pos| = δ / 2 := by
    rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]
  let s₁ := CamelState.mk (s.pos + δ / 2) (s.stomach - |(s.pos + δ / 2) - s.pos|) s.back s.stocks
  have hd2 : |s.pos - s₁.pos| = δ / 2 := by
    dsimp [s₁]; rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by linarith)]
  let s₂ := CamelState.mk s.pos (s₁.stomach - |s.pos - s₁.pos|) s₁.back s₁.stocks
  exact ⟨s₂, .cons (.walk s (s.pos + δ / 2) (by linarith) (by rw [hd1]; linarith))
      (.cons (.walk s₁ s.pos hs0 (by dsimp [s₁]; rw [hd1, hd2]; linarith)) (.nil s₂)),
    rfl, by dsimp [s₂, s₁]; rw [hd1, hd2]; ring, rfl, rfl,
    by dsimp [B2OnlyEatWalk]; exact ⟨trivial, trivial, trivial⟩,
    by dsimp [B2AllEatLe]; exact ⟨trivial, trivial, trivial⟩⟩

private lemma b2_greedy_eat_loop {s : CamelState} (hpos : 0 < s.pos) (hbk : s.back = 0)
    (hst0 : 0 ≤ s.stomach) (hst2 : s.stomach ≤ 2) :
    ∃ (s' : CamelState) (t_eat : CamelTrace 2 s s'), s'.pos = s.pos ∧ s'.back = 0 ∧
      0 ≤ s'.stomach ∧ s'.stomach ≤ 2 ∧ s'.stocks s.pos ≤ s.stocks s.pos ∧
      (∀ z ≠ s.pos, s'.stocks z = s.stocks z) ∧ B2OnlyEatWalk t_eat ∧ B2AllEatLe s.pos t_eat ∧
      (s'.pos ≤ s'.stomach ∨ (s'.stomach = min 2 (s.stomach + (s.stocks s.pos : ℝ)) ∧
        (s'.stomach < 2 → s'.stocks s.pos = 0))) := by
  induction hk : s.stocks s.pos generalizing s with
  | zero => exact ⟨s, .nil s, rfl, hbk, hst0, hst2, hk.le, fun _ _ ↦ rfl, trivial, trivial,
      Or.inr ⟨by rw [Nat.cast_zero, add_zero, min_eq_right hst2], fun _ ↦ hk⟩⟩
  | succ k ih =>
    by_cases hp_le : s.pos ≤ s.stomach
    · exact ⟨s, .nil s, rfl, hbk, hst0, hst2, hk.le, fun _ _ ↦ rfl,
        trivial, trivial, Or.inl hp_le⟩
    by_cases hst1 : s.stomach ≤ 1
    · have hs1 : 1 ≤ s.stocks s.pos := by omega
      let s₁ := CamelState.mk s.pos (s.stomach + 1) s.back (s.stocks - Finsupp.single s.pos 1)
      rcases ih (s := s₁) hpos hbk (by dsimp [s₁]; linarith) (by dsimp [s₁]; linarith)
          (by simp [s₁, hk]) with ⟨s', t, hsp, hbk', hst0', hst2', hstk', hoth, honly, hea, hres⟩
      refine ⟨s', .cons (.eatFromStock s hst1 hs1) t, hsp, hbk', hst0', hst2',
        le_trans hstk' (by omega), fun z hz ↦ by rw [hoth z hz]; simp [s₁, Ne.symm hz],
        ⟨trivial, honly⟩, ⟨le_rfl, hea⟩,
        hres.imp_right fun ⟨hm, hz⟩ ↦ ⟨by rw [hm]; dsimp [s₁]; push_cast; ring_nf, hz⟩⟩
    · push Not at hst1; have hs1 : 1 ≤ s.stocks s.pos := by omega
      rcases b2_burn_stomach (le_of_lt hpos) (δ := s.stomach - 1) (by linarith) (by linarith) with
        ⟨s₂, t₂, hs₂p, hs₂st, hs₂bk, hs₂stk, honly, hea⟩
      let s₃ :=
        CamelState.mk s₂.pos (s₂.stomach + 1) s₂.back (s₂.stocks - Finsupp.single s₂.pos 1)
      have hge2 : 2 ≤ s.stomach + ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      exact ⟨s₃, t₂.append (.cons (.eatFromStock s₂ (by linarith)
          (by rw [hs₂p, hs₂stk]; exact hs1)) (.nil s₃)),
        hs₂p, by dsimp [s₃]; linarith, by dsimp [s₃]; linarith,
        by dsimp [s₃]; linarith, by dsimp [s₃]; rw [hs₂p, hs₂stk, hk]; omega,
        fun z hz ↦ by dsimp [s₃]; rw [hs₂p, hs₂stk]; simp [Ne.symm hz],
        b2OnlyEatWalk_append honly (by dsimp [B2OnlyEatWalk]; exact ⟨trivial, trivial⟩),
        b2AllEatLe_append hea (by dsimp [B2AllEatLe]; exact ⟨le_of_eq hs₂p, trivial⟩),
        Or.inr ⟨by rw [min_eq_left hge2]; dsimp [s₃]; linarith,
          fun hlt ↦ by dsimp [s₃] at hlt; linarith⟩⟩

private lemma b2_sum_lt_split (f : ℝ →₀ ℕ) {y p : ℝ} (hyp : y < p) :
    f.sum (fun z n ↦ if z < p then n else 0) = f.sum (fun z n ↦ if z ≤ y then n else 0) +
      f.sum (fun z n ↦ if y < z ∧ z < p then n else 0) :=
  b2_sum_split f _ _ _ (fun z ↦ ⟨fun h ↦ (le_or_gt z y).imp_right (⟨·, h⟩),
    fun h ↦ h.elim (lt_of_le_of_lt · hyp) And.right⟩) (fun _ ⟨h1, h2, _⟩ ↦ not_lt_of_ge h1 h2)

private lemma b2_sum_split_le (f : ℝ →₀ ℕ) (y : ℝ) : f.sum (fun _ n ↦ n) =
    f.sum (fun z n ↦ if z ≤ y then n else 0) + f.sum (fun z n ↦ if y < z then n else 0) := by
  simpa using b2_sum_split f (fun _ ↦ True) (fun z ↦ z ≤ y) (fun z ↦ y < z)
    (fun z ↦ by simp [le_or_gt]) (fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2)

private lemma b2_sum_split_lt (f : ℝ →₀ ℕ) (p : ℝ) : f.sum (fun _ n ↦ n) =
    f.sum (fun z n ↦ if z < p then n else 0) + f.sum (fun z n ↦ if p ≤ z then n else 0) := by
  simpa using b2_sum_split f (fun _ ↦ True) (fun z ↦ z < p) (fun z ↦ p ≤ z)
    (fun z ↦ by simp [lt_or_ge]) (fun _ ⟨h1, h2⟩ ↦ not_le_of_gt h1 h2)

private def B2GInv (sc : CamelState) (strict : Bool) (p st : ℝ) : Prop :=
  (st = sc.stomach - (sc.pos - p) +
      if strict then sc.stocks.sum (fun z n ↦ if p < z then n else 0)
      else sc.stocks.sum (fun z n ↦ if p ≤ z then n else 0)) ∨
    (∃ p_hi, p ≤ p_hi ∧ p_hi ≤ sc.pos ∧ st = 2 - (p_hi - p) +
      if strict then sc.stocks.sum (fun z n ↦ if p < z ∧ z < p_hi then n else 0)
      else sc.stocks.sum (fun z n ↦ if p ≤ z ∧ z < p_hi then n else 0))

private lemma b2_sum_shift_gap {f : ℝ →₀ ℕ} {u p : ℝ} (hup : u < p)
    (hgap : ∀ z, u < z → z < p → f z = 0) :
    (f.sum (fun z n ↦ if u < z then n else 0) = f.sum (fun z n ↦ if p ≤ z then n else 0)) ∧
    ∀ p_hi, f.sum (fun z n ↦ if u < z ∧ z < p_hi then n else 0) =
      f.sum (fun z n ↦ if p ≤ z ∧ z < p_hi then n else 0) := by
  refine ⟨?_, fun p_hi ↦ ?_⟩ <;> simp only [Finsupp.sum] <;>
    refine Finset.sum_congr rfl fun z _ ↦ ?_
  · by_cases h1 : u < z <;> by_cases h2 : p ≤ z <;> simp only [h1, h2, ↓reduceIte]
    · exact hgap z h1 (lt_of_not_ge h2)
    · exact False.elim (h1 (lt_of_lt_of_le hup h2))
  · by_cases h1 : u < z <;> by_cases h2 : p ≤ z <;> by_cases h3 : z < p_hi <;>
      simp only [h1, h2, h3, and_self, and_true, and_false, ↓reduceIte]
    · exact hgap z h1 (lt_of_not_ge h2)
    · exact False.elim (h1 (lt_of_lt_of_le hup h2))

private lemma b2_greedy_step_reach {sc s' : CamelState} (hv_sc : sc.Valid 2)
    (t_ret : CamelTrace 2 sc s') (hs'_pos : s'.pos = 0) (hno : B2NoLeftCarry t_ret)
    (hsc_bk : sc.back = 0) {y p : ℝ} (hy0 : 0 ≤ y) (hyp : y < p) (hp_sc : p ≤ sc.pos)
    (hgap : ∀ z, y < z → z < p → sc.stocks z = 0) {g_st : ℝ}
    (hinv : B2GInv sc false p g_st) : p - y ≤ g_st := by
  rcases b2_split_first_le_ret t_ret (lt_of_lt_of_le hyp hp_sc) (hs'_pos ▸ hy0) hno with
    ⟨s_last, q, t_pre, h_step, _, happ_t, hall_pre, _, hsl_bk, hqy, hqbk, hno_pre, hq_stk⟩
  let t_aq := t_pre.append (.cons h_step (.nil q))
  have hv_q := t_aq.valid hv_sc
  have hsum_q := b2_sum_eq_of_agree q.stocks sc.stocks (fun z ↦ z ≤ y) hq_stk
  have hgap0 : sc.stocks.sum (fun z n ↦ if y < z ∧ z < p then n else 0) = 0 := by
    simp only [Finsupp.sum]; exact Finset.sum_eq_zero fun z _ ↦
      if hz : y < z ∧ z < p then by simp [hz, hgap z hz.1 hz.2] else by simp [hz]
  rcases hinv with h_unb | ⟨p_hi, hp_phi, hphi_sc, h_cap⟩
  · have hfuel := t_aq.totalFuel_eq
    have hwd : sc.pos - q.pos ≤ t_aq.walkDist :=
      le_trans (le_abs_self _) (abs_sub_comm q.pos sc.pos ▸ t_aq.end_sub_start_le_walkDist)
    have hq_tot := b2_sum_split_le q.stocks y; rw [hsum_q] at hq_tot
    have hsc_tot := b2_sum_split_lt sc.stocks p
    rw [b2_sum_lt_split sc.stocks hyp, hgap0, add_zero] at hsc_tot
    simp only [CamelState.totalFuel_def, CamelState.totalBananas_def, CamelState.totalStocks_def,
      hqbk, hsc_bk, zero_add, hq_tot, hsc_tot] at hfuel; push_cast at hfuel h_unb
    linarith [hv_q.2.1, show (0 : ℝ) ≤ q.stocks.sum fun a b ↦ if y < a then (b : ℝ) else 0 from
      Finsupp.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity]
  · have hq_last : q.stocks = s_last.stocks := by cases h_step with
      | walk _ _ _ => rfl | _ => exact False.elim (by dsimp at hqy; linarith)
    have h_split_phi : ∃ (r : CamelState) (t_sr : CamelTrace 2 sc r) (t_rq : CamelTrace 2 r q),
        p_hi ≤ r.pos ∧ r.back = 0 ∧ r.stomach ≤ 2 ∧ TraceAll (fun s ↦ y < s.pos) t_sr ∧
        B2NoLeftCarry t_sr ∧ (∀ z, p_hi ≤ z → q.stocks z = r.stocks z) := by
      by_cases hsl_ge : p_hi ≤ s_last.pos
      · exact ⟨s_last, t_pre, .cons h_step (.nil q), hsl_ge, hsl_bk, (t_pre.valid hv_sc).2.2.1,
          hall_pre, b2NoLeftCarry_left_of_append (b2NoLeftCarry_left_of_append (happ_t ▸ hno)),
          fun _ _ ↦ DFunLike.congr_fun hq_last _⟩
      · rcases b2_split_last_ge_aux t_pre (not_le.mp hsl_ge)
            (b2NoLeftCarry_left_of_append hno_pre) with
          hall_lt | ⟨r, _, t_sr, hr, t_pre2, happ_sr, hr_pos, hr_bk, hno_sr, hall_lt', hr'_stk⟩
        · exact False.elim (by have := hall_lt.start; linarith)
        · exact ⟨r, t_sr, .cons hr (t_pre2.append (.cons h_step (.nil q))), hr_pos, hr_bk,
            (t_sr.valid hv_sc).2.2.1, b2TraceAll_left_of_append (happ_sr ▸ hall_pre), hno_sr,
            fun z hz ↦ by rw [DFunLike.congr_fun hq_last z,
              b2_stocks_eq_of_traceAll_lt t_pre2 hall_lt' z hz, hr'_stk]⟩
    rcases h_split_phi with ⟨r, t_sr, t_rq, hr_pos, hr_bk, hr_st2, hall_sr, hno_sr, hq_ge_r⟩
    have hlt_mono := b2BananasLt_mono (y := p_hi) hno_sr
    simp only [b2BananasLt, not_lt.mpr hr_pos, not_lt.mpr hphi_sc, ite_false,
      zero_add] at hlt_mono
    have hyp_hi : y < p_hi := lt_of_lt_of_le hyp hp_phi
    have heq_y_r := b2_sum_eq_of_agree r.stocks sc.stocks (fun z ↦ z ≤ y)
      (b2_stocks_eq_of_traceAll_gt t_sr hall_sr)
    rw [b2_sum_lt_split r.stocks hyp_hi, b2_sum_lt_split sc.stocks hyp_hi, heq_y_r] at hlt_mono
    have hsc_mid_eq := (b2_sum_shift_gap hyp hgap).2 p_hi
    have hfuel := t_rq.totalFuel_eq; have hwd : r.pos - q.pos ≤ t_rq.walkDist :=
      le_trans (le_abs_self _) (abs_sub_comm q.pos r.pos ▸ t_rq.end_sub_start_le_walkDist)
    have hq_s := b2_sum_split_lt q.stocks p_hi
    rw [b2_sum_lt_split q.stocks hyp_hi, hsum_q,
      b2_sum_eq_of_agree q.stocks r.stocks (fun z ↦ p_hi ≤ z) hq_ge_r, add_assoc] at hq_s
    have hr_s := b2_sum_split_lt r.stocks p_hi
    rw [b2_sum_lt_split r.stocks hyp_hi, heq_y_r, add_assoc] at hr_s
    simp only [CamelState.totalFuel_def, CamelState.totalBananas_def, CamelState.totalStocks_def,
      hqbk, hr_bk, zero_add, hq_s, hr_s] at hfuel
    have hmid_real : r.stocks.sum (fun z n ↦ if y < z ∧ z < p_hi then (n : ℝ) else 0) ≤
        sc.stocks.sum (fun z n ↦ if p ≤ z ∧ z < p_hi then (n : ℝ) else 0) := by
      exact_mod_cast (by omega : r.stocks.sum (fun z n ↦ if y < z ∧ z < p_hi then n else 0) ≤
        sc.stocks.sum (fun z n ↦ if p ≤ z ∧ z < p_hi then n else 0))
    push_cast at hfuel h_cap; linarith [hv_q.2.1, hr_st2, show (0 : ℝ) ≤ q.stocks.sum fun a b ↦
      if y < a ∧ a < p_hi then (b : ℝ) else 0 from
      Finsupp.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity]

private lemma b2_greedy_inv_after_eat {sc g g₁ : CamelState} (hgp : g.pos ≤ sc.pos)
    (hstk : ∀ z ≤ g.pos, g.stocks z = sc.stocks z) (hinv : B2GInv sc true g.pos g.stomach)
    (hg₁_2 : g₁.stomach ≤ 2) (hg₁_eq : g₁.stomach = min 2 (g.stomach + (g.stocks g.pos : ℝ))) :
    B2GInv sc false g.pos g₁.stomach := by
  dsimp [B2GInv] at hinv ⊢; by_cases hg1_2 : g₁.stomach = 2
  · refine Or.inr ⟨g.pos, le_rfl, hgp, ?_⟩
    have h0 : sc.stocks.sum (fun z n ↦ if g.pos ≤ z ∧ z < g.pos then n else 0) = 0 := by
      simp only [Finsupp.sum]; exact Finset.sum_eq_zero fun z _ ↦ by split_ifs <;> linarith
    rw [hg1_2, h0]; ring
  · have hlt2 : g₁.stomach < 2 := lt_of_le_of_ne hg₁_2 hg1_2
    have hg1_val : g₁.stomach = g.stomach + (sc.stocks g.pos : ℝ) := by
      rw [hg₁_eq, hstk g.pos le_rfl] at hlt2 ⊢
      exact min_eq_right (le_of_lt (by simpa [min_lt_iff] using hlt2))
    rcases hinv with h_unb | ⟨p_hi, hp_phi, hphi_sc, h_cap⟩
    · have hpeel := b2_sum_peel sc.stocks (fun z ↦ g.pos ≤ z) (fun z ↦ g.pos < z) g.pos
        (fun z ↦ by rw [le_iff_eq_or_lt, eq_comm]) (lt_irrefl _)
      left; rw [hg1_val, h_unb, hpeel]; push_cast; ring
    · rcases eq_or_lt_of_le hp_phi with rfl | hlt_phi
      · have h0 : sc.stocks.sum (fun z n ↦ if g.pos < z ∧ z < g.pos then n else 0) = 0 := by
          simp only [Finsupp.sum]; exact Finset.sum_eq_zero fun z _ ↦ by split_ifs <;> linarith
        linarith [show (0 : ℝ) ≤ (sc.stocks g.pos : ℝ) by positivity]
      · have hpeel := b2_sum_peel sc.stocks (fun z ↦ g.pos ≤ z ∧ z < p_hi)
          (fun z ↦ g.pos < z ∧ z < p_hi) g.pos
          (fun z ↦ ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp (·.symm) (⟨·, h2⟩),
            fun h ↦ h.elim (fun h1 ↦ by subst h1; exact ⟨le_rfl, hlt_phi⟩)
              fun ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩⟩) (fun ⟨h, _⟩ ↦ lt_irrefl _ h)
        right; exact ⟨p_hi, le_of_lt hlt_phi, hphi_sc,
          by rw [hg1_val, h_cap, hpeel]; push_cast; ring⟩

private lemma b2_greedy_walk_next {sc s' g₁ : CamelState} (hv_sc : sc.Valid 2)
    (t_ret : CamelTrace 2 sc s') (hs'_pos : s'.pos = 0) (hno : B2NoLeftCarry t_ret)
    (hsc_bk : sc.back = 0) {p nxt : ℝ} (hnxt0 : 0 ≤ nxt) (hnxtp : nxt < p) (hp_sc : p ≤ sc.pos)
    (hg₁p : g₁.pos = p) (hg₁bk : g₁.back = 0) (hg₁_2 : g₁.stomach ≤ 2)
    (hgap : ∀ z, nxt < z → z < p → sc.stocks z = 0) (hinv1 : B2GInv sc false p g₁.stomach) :
    ∃ (g₂ : CamelState) (t_w : CamelTrace 2 g₁ g₂), g₂.pos = nxt ∧ g₂.back = 0 ∧
      0 ≤ g₂.stomach ∧ g₂.stomach ≤ 2 ∧ g₂.stocks = g₁.stocks ∧ B2OnlyEatWalk t_w ∧
      B2AllEatLe p t_w ∧ B2GInv sc true nxt g₂.stomach := by
  have hreach := b2_greedy_step_reach hv_sc t_ret hs'_pos hno hsc_bk hnxt0 hnxtp hp_sc hgap hinv1
  have hd : |nxt - g₁.pos| ≤ g₁.stomach := by rw [hg₁p, abs_of_nonpos (by linarith)]; linarith
  let g₂ := CamelState.mk nxt (g₁.stomach - |nxt - g₁.pos|) g₁.back g₁.stocks
  have hg₂_st : g₂.stomach = g₁.stomach - (p - nxt) := by
    dsimp [g₂]; rw [hg₁p, abs_of_nonpos (by linarith)]; ring
  have hsh := b2_sum_shift_gap hnxtp hgap
  refine ⟨g₂, .cons (.walk g₁ nxt hnxt0 hd) (.nil g₂), rfl, hg₁bk, by linarith, by linarith, rfl,
    by dsimp [B2OnlyEatWalk]; exact ⟨trivial, trivial⟩,
    by dsimp [B2AllEatLe]; exact ⟨trivial, trivial⟩, ?_⟩
  dsimp [B2GInv] at hinv1 ⊢
  rcases hinv1 with h_unb | ⟨p_hi, hp_phi, hphi_sc, h_cap⟩
  · left; rw [hg₂_st, h_unb, hsh.1]; ring
  · right; exact ⟨p_hi, le_trans (le_of_lt hnxtp) hp_phi, hphi_sc,
      by rw [hg₂_st, h_cap, hsh.2 p_hi]; ring⟩

private lemma b2_greedy_reach_u {sc s' : CamelState} (hv_sc : sc.Valid 2)
    (t_ret : CamelTrace 2 sc s') (hs'_pos : s'.pos = 0) (hno : B2NoLeftCarry t_ret)
    (hsc_bk : sc.back = 0) {u : ℝ} (hu0 : 0 ≤ u) :
    ∀ (k : ℕ) (g : CamelState), u < g.pos → g.pos ≤ sc.pos → g.back = 0 → 0 ≤ g.stomach →
      g.stomach ≤ 2 → (∀ z ≤ g.pos, g.stocks z = sc.stocks z) → B2GInv sc true g.pos g.stomach →
      (sc.stocks.support.filter (fun z ↦ u < z ∧ z < g.pos)).card ≤ k →
      ∃ (g_end : CamelState) (t_g : CamelTrace 2 g g_end), g_end.pos = u ∧ g_end.back = 0 ∧
        0 ≤ g_end.stomach ∧ g_end.stomach ≤ 2 ∧ (∀ z ≤ u, g_end.stocks z = sc.stocks z) ∧
        B2OnlyEatWalk t_g ∧ B2AllEatLe g.pos t_g ∧
        (u ≤ g_end.stomach ∨ B2GInv sc true u g_end.stomach) := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro g hug hgp hbk hst0 hst2 hstk hinv hcard
    rcases b2_greedy_eat_loop (lt_of_le_of_lt hu0 hug) hbk hst0 hst2 with
      ⟨g₁, t_eat, hg₁p, hg₁bk, hg₁_0, hg₁_2, _, hg₁_oth, honly1, hea1, hres⟩
    have hg₁_stk : ∀ z ≤ g.pos, z ≠ g.pos → g₁.stocks z = sc.stocks z := fun z _ hne ↦ by
      rw [hg₁_oth z hne, hstk z (by linarith)]
    rcases hres with hstay | ⟨hg₁_eq, _⟩
    · have hd : |u - g₁.pos| ≤ g₁.stomach := by rw [hg₁p, abs_of_nonpos (by linarith)]; linarith
      let g₂ := CamelState.mk u (g₁.stomach - |u - g₁.pos|) g₁.back g₁.stocks
      have hg₂s : g₂.stomach = g₁.stomach - (g.pos - u) := by
        dsimp [g₂]; rw [hg₁p, abs_of_nonpos (by linarith)]; ring
      exact ⟨g₂, t_eat.append (.cons (.walk g₁ u hu0 hd) (.nil g₂)), rfl, hg₁bk, by linarith,
        by linarith, fun z hz ↦ hg₁_stk z (le_trans hz hug.le) (ne_of_lt (lt_of_le_of_lt hz hug)),
        b2OnlyEatWalk_append honly1 (by dsimp [B2OnlyEatWalk]; exact ⟨trivial, trivial⟩),
        b2AllEatLe_append hea1 (by dsimp [B2AllEatLe]; exact ⟨trivial, trivial⟩),
        Or.inl (by rw [hg₁p] at hstay; linarith)⟩
    · have hinv1 := b2_greedy_inv_after_eat hgp hstk hinv hg₁_2 hg₁_eq
      let S := sc.stocks.support.filter (fun z ↦ u < z ∧ z < g.pos)
      by_cases hS : S.Nonempty
      · let y := S.max' hS; have hy_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
        have huy : u < y := hy_mem.2.1; have hyp : y < g.pos := hy_mem.2.2
        have hgap : ∀ z, y < z → z < g.pos → sc.stocks z = 0 := fun z h1 h2 ↦ by_contra fun h ↦ by
          linarith [Finset.le_max' S z (Finset.mem_filter.mpr
            ⟨Finsupp.mem_support_iff.mpr h, lt_trans huy h1, h2⟩)]
        rcases b2_greedy_walk_next hv_sc t_ret hs'_pos hno hsc_bk (le_trans hu0 huy.le) hyp hgp
            hg₁p hg₁bk hg₁_2 hgap hinv1 with
          ⟨g₂, t_w, hg₂p, hg₂bk, hg₂_0, hg₂_2, hg₂_stk, honly_w, hea_w, hinv2⟩
        have hlt_c : (sc.stocks.support.filter (fun z ↦ u < z ∧ z < g₂.pos)).card < k :=
          lt_of_lt_of_le (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ by
            have hz' := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hz'.1, hz'.2.1, lt_trans (hg₂p ▸ hz'.2.2) hyp⟩).mpr
            ⟨y, Finset.max'_mem S hS, fun hy ↦ lt_irrefl y (hg₂p ▸
              (Finset.mem_filter.mp hy).2.2)⟩)) hcard
        have hg₂_sc : ∀ z ≤ g₂.pos, g₂.stocks z = sc.stocks z := fun z hz ↦ by
          rw [hg₂p] at hz; rw [hg₂_stk]; exact hg₁_stk z (le_trans hz hyp.le)
            (ne_of_lt (lt_of_le_of_lt hz hyp))
        rcases ih _ hlt_c g₂ (hg₂p ▸ huy) (hg₂p ▸ le_trans hyp.le hgp) hg₂bk hg₂_0 hg₂_2
            hg₂_sc (hg₂p ▸ hinv2) le_rfl with
          ⟨g_e, t_tl, hpe, hbke, hst0e, hst2e, hstke, honly_t, hea_t, he_r⟩
        exact ⟨g_e, (t_eat.append t_w).append t_tl, hpe, hbke, hst0e, hst2e, hstke,
          b2OnlyEatWalk_append (b2OnlyEatWalk_append honly1 honly_w) honly_t,
          b2AllEatLe_append (b2AllEatLe_append hea1 hea_w)
            (b2AllEatLe_mono (hg₂p ▸ hyp.le) hea_t), he_r⟩
      · have hgap : ∀ z, u < z → z < g.pos → sc.stocks z = 0 := fun z h1 h2 ↦ by_contra fun h ↦
          Finset.notMem_empty z ((Finset.not_nonempty_iff_eq_empty.mp hS) ▸
            Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, h1, h2⟩)
        rcases b2_greedy_walk_next hv_sc t_ret hs'_pos hno hsc_bk hu0 hug hgp hg₁p hg₁bk hg₁_2
            hgap hinv1 with ⟨g₂, t_w, hg₂p, hg₂bk, hg₂_0, hg₂_2, hg₂_stk, honly_w, hea_w, hinv2⟩
        exact ⟨g₂, t_eat.append t_w, hg₂p, hg₂bk, hg₂_0, hg₂_2, fun z hz ↦ by
            rw [hg₂_stk]; exact hg₁_stk z (le_trans hz hug.le) (ne_of_lt (lt_of_le_of_lt hz hug)),
          b2OnlyEatWalk_append honly1 honly_w, b2AllEatLe_append hea1 hea_w, Or.inr hinv2⟩

private lemma b2_stocks_le_of_maxPos_le {a b : CamelState} (t : CamelTrace 2 a b) {M : ℝ}
    (ha : ∀ z ∈ a.stocks.support, z ≤ M) (hmax : t.maxPos ≤ M) :
    ∀ z ∈ b.stocks.support, z ≤ M := by
  induction t with | nil _ => exact ha | @cons _ _ _ h _ ih =>
    simp only [CamelTrace.maxPos_cons, max_le_iff] at hmax; refine ih (fun z hz ↦ ?_) hmax.2
    cases h with
    | drop _ _ => exact (Finset.mem_union.mp (Finsupp.support_add hz)).elim (ha z) fun h2 ↦
        (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) ▸ hmax.1
    | pickUp _ _ _ | eatFromStock _ _ => exact ha z (Finsupp.support_tsub hz)
    | eatFromBack _ _ | walk _ _ _ => exact ha z hz

private lemma b2_split_last_maxPos {a s' : CamelState} (t : CamelTrace 2 a s')
    (hlt : s'.pos < t.maxPos) (hno : B2NoLeftCarry t) :
    ∃ (sc : CamelState) (t_out : CamelTrace 2 a sc) (t_ret : CamelTrace 2 sc s'),
      sc.pos = t.maxPos ∧ sc.back = 0 ∧ t_out.maxPos ≤ sc.pos ∧
      B2NoLeftCarry t_out ∧ B2NoLeftCarry t_ret := by
  induction t with | nil _ => simp at hlt | @cons s₁ s₂ s₃ h tr ih =>
    simp only [CamelTrace.maxPos_cons] at hlt ⊢
    rcases le_or_gt s₁.pos tr.maxPos with hle | hgt
    · rw [max_eq_right hle] at hlt ⊢
      rcases ih hlt hno.2 with ⟨sc, t_out, t_ret, hsc_p, hsc_bk, hout_max, hno_out, hno_ret⟩
      exact ⟨sc, .cons h t_out, t_ret, hsc_p, hsc_bk, max_le (hsc_p ▸ hle) hout_max,
        ⟨hno.1, hno_out⟩, hno_ret⟩
    · rw [max_eq_left hgt.le]; exact ⟨s₁, .nil s₁, .cons h tr, rfl,
        hno.1 (lt_of_le_of_lt tr.left_le_maxPos hgt), le_rfl, trivial, hno⟩

private lemma b2_greedy_split_at_u {sc s' : CamelState} (hv_sc : sc.Valid 2)
    (t_ret : CamelTrace 2 sc s') (hs'_pos : s'.pos = 0) (hno_ret : B2NoLeftCarry t_ret)
    (hsc_bk : sc.back = 0) (hsup : ∀ z ∈ sc.stocks.support, z ≤ sc.pos)
    {u : ℝ} (hu0 : 0 ≤ u) (husc : u < sc.pos) :
    ∃ (sm_u s_mono : CamelState) (_t_hi : CamelTrace 2 sc sm_u) (t_lo : CamelTrace 2 sm_u s_mono),
      sm_u.pos = u ∧ sm_u.back = 0 ∧ sm_u.Valid 2 ∧ s_mono.pos = 0 ∧ B2OnlyEatWalk t_lo ∧
      B2AllEatLe u t_lo ∧ (∀ z ≤ u, sm_u.stocks z = sc.stocks z) ∧ sm_u.stomach + (sc.pos - u) ≤
        sc.stomach + (sc.stocks.sum fun z n ↦ if u < z then (n : ℝ) else 0) := by
  have hsc0 : sc.stocks.sum (fun z n ↦ if sc.pos < z then n else 0) = 0 := by
    simp only [Finsupp.sum]; exact Finset.sum_eq_zero fun z hz ↦ if h : sc.pos < z then
      False.elim (lt_irrefl z (lt_of_le_of_lt (hsup z hz) h)) else by simp [h]
  rcases b2_greedy_reach_u hv_sc t_ret hs'_pos hno_ret hsc_bk hu0 _ sc husc le_rfl hsc_bk
      hv_sc.2.1 hv_sc.2.2.1 (fun _ _ ↦ rfl) (Or.inl (by dsimp [B2GInv]; rw [hsc0]; ring))
      le_rfl with ⟨sm_u, t_hi, hsm_p, hsm_bk, hsm_st0, hsm_st2, hsm_stk, _, _, hsm_res⟩
  have hv_sm : sm_u.Valid 2 := ⟨hu0.trans_eq hsm_p.symm, hsm_st0, hsm_st2,
    by rw [hsm_bk]; norm_num, fun z hz ↦ (t_hi.valid hv_sc).2.2.2.2 z hz⟩
  have hfuel_bound : sm_u.stomach + (sc.pos - u) ≤
      sc.stomach + (sc.stocks.sum fun z n ↦ if u < z then (n : ℝ) else 0) := by
    have hfuel := t_hi.totalFuel_eq; have hwd : sc.pos - u ≤ t_hi.walkDist := le_trans
      (le_abs_self _) (hsm_p ▸ abs_sub_comm sm_u.pos sc.pos ▸ t_hi.end_sub_start_le_walkDist)
    have h1' := b2_sum_split_le sm_u.stocks u
    rw [b2_sum_eq_of_agree sm_u.stocks sc.stocks (fun z ↦ z ≤ u) hsm_stk] at h1'
    simp only [CamelState.totalFuel_def, CamelState.totalBananas_def, CamelState.totalStocks_def,
      hsm_bk, hsc_bk, h1', b2_sum_split_le sc.stocks u] at hfuel
    push_cast at hfuel; linarith [show (0 : ℝ) ≤ sm_u.stocks.sum fun z n ↦
      if u < z then (n : ℝ) else 0 from Finsupp.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity]
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · exact ⟨sm_u, sm_u, t_hi, .nil sm_u, hsm_p, hsm_bk, hv_sm, hsm_p, trivial, trivial,
      hsm_stk, hfuel_bound⟩
  · rcases hsm_res with hstay | hinv_u
    · have hd : |0 - sm_u.pos| ≤ sm_u.stomach := by
        rw [hsm_p, zero_sub, abs_neg, abs_of_nonneg hu0]; exact hstay
      let s_mono := CamelState.mk 0 (sm_u.stomach - |0 - sm_u.pos|) sm_u.back sm_u.stocks
      exact ⟨sm_u, s_mono, t_hi, .cons (.walk sm_u 0 le_rfl hd) (.nil s_mono), hsm_p, hsm_bk,
        hv_sm, rfl, by dsimp [B2OnlyEatWalk]; exact ⟨trivial, trivial⟩,
        by dsimp [B2AllEatLe]; exact ⟨trivial, trivial⟩, hsm_stk, hfuel_bound⟩
    · rcases b2_greedy_reach_u hv_sc t_ret hs'_pos hno_ret hsc_bk le_rfl _ sm_u (hsm_p ▸ hu_pos)
          (hsm_p ▸ husc.le) hsm_bk hsm_st0 hsm_st2 (fun z hz ↦ hsm_stk z (hsm_p ▸ hz))
          (by simpa [hsm_p] using hinv_u) le_rfl with ⟨s_m, t_lo, hs_p, _, _, _, _, ho, he, _⟩
      exact ⟨sm_u, s_m, t_hi, t_lo, hsm_p, hsm_bk, hv_sm, hs_p, ho, hsm_p ▸ he, hsm_stk,
        hfuel_bound⟩

private lemma b2_split_last_le_aux {u : ℝ} {a b : CamelState} (t : CamelTrace 2 a b)
    (hb : u < b.pos) :
    TraceAll (fun s ↦ u < s.pos) t ∨
    ∃ (p q : CamelState) (t_pre : CamelTrace 2 a p) (hpq : CamelStep 2 p q)
      (t_hi : CamelTrace 2 q b), (t_pre.append (.cons hpq (.nil q))).append t_hi = t ∧
      p.pos ≤ u ∧ u < q.pos ∧ TraceAll (fun s ↦ u < s.pos) t_hi ∧
      q.stocks = p.stocks ∧ q.back = p.back ∧ q.stomach = p.stomach - (q.pos - p.pos) := by
  induction t with | nil s => exact Or.inl (.nil s hb) | @cons s₁ s₂ s₃ h tr ih =>
    rcases ih hb with hall | ⟨p, q, t_pre, hpq, t_hi, happ, hp, hq, hall_hi, h1, h2, h3⟩
    · rcases lt_or_ge u s₁.pos with hlt | hle
      · exact Or.inl (.cons h hlt hall)
      · have hs₂ : u < s₂.pos := hall.start
        cases h with
        | walk x' hx' hd => exact Or.inr ⟨s₁, _, .nil s₁, .walk s₁ x' hx' hd, tr, rfl, hle,
            hs₂, hall, rfl, rfl, by dsimp at hs₂ ⊢; rw [abs_of_nonneg (by linarith)]⟩
        | _ => exact False.elim (by dsimp at hs₂; linarith)
    · exact Or.inr ⟨p, q, .cons h t_pre, hpq, t_hi, by simp [happ], hp, hq, hall_hi, h1, h2, h3⟩

private lemma b2_mapDomain_min_lt (f : ℝ →₀ ℕ) {u z : ℝ} (hz : z < u) :
    (f.mapDomain (fun v ↦ min v u)) z = f z := by
  induction f using Finsupp.induction with | zero => simp | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]; simp only [Finsupp.coe_add,
      Pi.add_apply, ih]
    by_cases hau : a < u
    · rw [min_eq_left (le_of_lt hau)]
    · have ha' := not_lt.mp hau
      simp [ne_of_gt (lt_of_lt_of_le hz (le_min ha' (le_rfl : u ≤ u))),
        ne_of_gt (lt_of_lt_of_le hz ha')]

private lemma b2_mapDomain_min_eq (f : ℝ →₀ ℕ) (u : ℝ) :
    (f.mapDomain (fun v ↦ min v u)) u = f.sum (fun v n ↦ if u ≤ v then n else 0) := by
  induction f using Finsupp.induction with | zero => simp | single_add a b f _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp),
      Finsupp.sum_single_index (by simp)]
    simp only [Finsupp.coe_add, Pi.add_apply, ih]; by_cases hua : u ≤ a <;> simp [hua]

private lemma b2_walk_with_back {s : CamelState} (hv : s.Valid 2) {x' : ℝ} (hx' : 0 ≤ x')
    (hd : |x' - s.pos| ≤ s.stomach + (s.back : ℝ)) :
    ∃ (s' : CamelState) (_t : CamelTrace 2 s s'), s'.Valid 2 ∧ s'.pos = x' ∧
      s'.stocks = s.stocks ∧
      s'.stomach + (s'.back : ℝ) = s.stomach + (s.back : ℝ) - |x' - s.pos| := by
  induction hk : s.back generalizing s with
  | zero => exact ⟨_, .cons (.walk s x' hx' (by simpa [hk] using hd)) (.nil _),
      (CamelStep.walk s x' hx' (by simpa [hk] using hd)).valid hv, rfl, rfl, by simp [hk]⟩
  | succ k ih =>
    rcases le_or_gt |x' - s.pos| s.stomach with hle | hgt
    · exact ⟨_, .cons (.walk s x' hx' hle) (.nil _), (CamelStep.walk s x' hx' hle).valid hv,
        rfl, rfl, by simp [hk]; ring⟩
    · let L := |x' - s.pos|; have hL : 0 < L := lt_of_le_of_lt hv.2.1 hgt
      let θ := s.stomach / L; have hθ0 : 0 ≤ θ := div_nonneg hv.2.1 hL.le
      have hθ1 : θ < 1 := (div_lt_one hL).mpr hgt; let xm := (1 - θ) * s.pos + θ * x'
      have ha1 : |xm - s.pos| = s.stomach := by
        rw [show xm - s.pos = θ * (x' - s.pos) by dsimp [xm]; ring, abs_mul, abs_of_nonneg hθ0]
        exact div_mul_cancel₀ s.stomach hL.ne'
      have ha2 : |x' - xm| = L - s.stomach := by
        rw [show x' - xm = (1 - θ) * (x' - s.pos) by dsimp [xm]; ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hθ1.le), sub_mul, one_mul,
          div_mul_cancel₀ s.stomach hL.ne']
      let s₁ := CamelState.mk xm (s.stomach - |xm - s.pos|) s.back s.stocks
      let s₂ := CamelState.mk s₁.pos (s₁.stomach + 1) (s₁.back - 1) s₁.stocks
      have h1 : CamelStep 2 s s₁ := .walk s xm
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1.le) hv.1) (mul_nonneg hθ0 hx')) ha1.le
      have h2 : CamelStep 2 s₁ s₂ :=
        .eatFromBack s₁ (by dsimp [s₁]; linarith) (by dsimp [s₁]; omega)
      rcases ih (h2.valid (h1.valid hv)) (by
          dsimp [s₂, s₁]; rw [show s.back - 1 = k by omega]; rw [ha1, ha2]
          rw [hk] at hd; push_cast at hd; change |x' - s.pos| ≤ _ at hd
          have hL_eq : L = |x' - s.pos| := rfl
          linarith)
          (by dsimp [s₂, s₁]; omega) with
        ⟨s', t, hv', hp', hstk', hsum'⟩
      exact ⟨s', .cons h1 (.cons h2 t), hv', hp', hstk', by
        change s'.stomach + (s'.back : ℝ) = s.stomach + ((k + 1 : ℕ) : ℝ) - L
        rw [hsum']; dsimp [s₂, s₁]; rw [ha1, ha2]; push_cast; ring⟩

private lemma b2_prepare_shift_start {s : CamelState} (hv : s.Valid 2)
    (hbk0 : s.back = 0) {base extra : ℕ} (hstk : s.stocks s.pos = base + extra)
    {need : ℝ} (hneed4 : need ≤ 4) (hneed_le : need ≤ s.stomach + extra) :
    ∃ (curr : CamelState) (_t : CamelTrace 2 s curr), curr.Valid 2 ∧ curr.pos = s.pos ∧
      need ≤ curr.stomach + (curr.back : ℝ) ∧ base ≤ curr.stocks s.pos ∧
      (∀ z ≠ s.pos, curr.stocks z = s.stocks z) := by
  have pick : ∀ {q : CamelState} (c : ℕ), q.Valid 2 → q.back = 0 → c ≤ 2 → c ≤ q.stocks q.pos →
      ∃ (r : CamelState) (_ : CamelTrace 2 q r), r.Valid 2 ∧ r.pos = q.pos ∧
        r.stomach = q.stomach ∧ r.back = c ∧ r.stocks q.pos = q.stocks q.pos - c ∧
        ∀ z ≠ q.pos, r.stocks z = q.stocks z := fun {q} c hq hb _ hs ↦
    ⟨_, .cons (.pickUp q c (by omega) hs) (.nil _), (CamelStep.pickUp q c (by omega) hs).valid hq,
      rfl, rfl, by simp [hb], by simp, fun z hz ↦ by simp [Ne.symm hz]⟩
  have eat1 : ∀ {q : CamelState}, q.Valid 2 → q.stomach ≤ 1 → 1 ≤ q.stocks q.pos →
      ∃ (c : CamelState) (_ : CamelTrace 2 q c), c.Valid 2 ∧ c.pos = q.pos ∧
        c.stomach = q.stomach + 1 ∧ c.back = q.back ∧ c.stocks q.pos = q.stocks q.pos - 1 ∧
        ∀ z ≠ q.pos, c.stocks z = q.stocks z := fun {q} hq hst hs ↦
    ⟨_, .cons (.eatFromStock q hst hs) (.nil _), (CamelStep.eatFromStock q hst hs).valid hq,
      rfl, rfl, rfl, by simp, fun z hz ↦ by simp [Ne.symm hz]⟩
  by_cases h1 : need ≤ s.stomach + ((min extra 2 : ℕ) : ℝ)
  · rcases pick (min extra 2) hv hbk0 (Nat.min_le_right ..) (by omega) with
      ⟨c, t, hvc, hcp, _, hcb, hck, hco⟩
    exact ⟨c, t, hvc, hcp, by rw [hcb]; linarith, by omega, hco⟩
  · push Not at h1
    have hex3 : 3 ≤ extra := by_contra fun h ↦ by
      push Not at h; rw [Nat.min_eq_left (by omega : extra ≤ 2)] at h1; linarith
    rw [Nat.min_eq_right (by omega : 2 ≤ extra)] at h1; push_cast at h1
    suffices hprep : ∃ (q : CamelState) (_ : CamelTrace 2 s q), q.Valid 2 ∧ q.pos = s.pos ∧
        q.back = 0 ∧ need ≤ q.stomach + 2 ∧ base + 2 ≤ q.stocks s.pos ∧
        ∀ z ≠ s.pos, q.stocks z = s.stocks z by
      rcases hprep with ⟨q, t₁, hvq, hqp, hqb, _, hqk, hqo⟩
      rcases pick 2 hvq hqb le_rfl (by rw [hqp]; omega) with ⟨c, t₂, hvc, hcp, _, hcb, hck, hco⟩
      exact ⟨c, t₁.append t₂, hvc, hcp.trans hqp, by rw [hcb]; push_cast; linarith,
        by rw [hqp] at hck; omega, fun z hz ↦ by rw [hco z (by rwa [hqp]), hqo z hz]⟩
    by_cases hneed3 : need ≤ s.stomach + 3
    · rcases b2_burn_stomach hv.1 (δ := max 0 (s.stomach - 1)) (le_max_left _ _)
          (max_le hv.2.1 (by linarith)) with ⟨s₁, t₁, hp1, hs1, hbk1, hstk1, _⟩
      rcases eat1 (t₁.valid hv) (by linarith [le_max_right 0 (s.stomach - 1)])
          (by rw [hp1, hstk1, hstk]; omega) with ⟨s₂, t₂, hv2, hp2, hs2, hbk2, hk2, ho2⟩
      exact ⟨s₂, t₁.append t₂, hv2, hp2.trans hp1, hbk2.trans (hbk1.trans hbk0), by
        rcases le_total s.stomach 1 with h | h <;> [rw [max_eq_left (by linarith)] at hs1;
          rw [max_eq_right (by linarith)] at hs1] <;> linarith,
        by rw [hp1, hstk1, hstk] at hk2; omega, fun z hz ↦ by rw [ho2 z (by rwa [hp1]), hstk1]⟩
    · push Not at hneed3
      have hex4 : 4 ≤ extra := by_contra fun h ↦ by
        push Not at h; have : (extra : ℝ) ≤ 3 := by exact_mod_cast (by omega : extra ≤ 3)
        linarith
      rcases b2_burn_stomach hv.1 (δ := s.stomach) hv.2.1 le_rfl with
        ⟨s₁, t₁, hp1, _, hbk1, hstk1, _⟩
      rcases eat1 (t₁.valid hv) (by linarith) (by rw [hp1, hstk1, hstk]; omega) with
        ⟨s₂, t₂, hv2, hp2, hs2, hbk2, hk2, ho2⟩
      rcases eat1 hv2 (by linarith) (by rw [hp2, hp1]; rw [hp1, hstk1, hstk] at hk2; omega) with
        ⟨s₃, t₃, hv3, hp3, hs3, hbk3, hk3, ho3⟩
      exact ⟨s₃, (t₁.append t₂).append t₃, hv3, hp3.trans (hp2.trans hp1),
        hbk3.trans (hbk2.trans (hbk1.trans hbk0)), by linarith,
        by rw [hp1, hstk1, hstk] at hk2; rw [hp2, hp1] at hk3; omega,
        fun z hz ↦ by rw [ho3 z (by rwa [hp2, hp1]), ho2 z (by rwa [hp1]), hstk1]⟩

private lemma b2_simulate_shift {u x : ℝ} (hx0 : 0 ≤ x) {s₁ s₂ : CamelState}
    (t : CamelTrace 2 s₁ s₂) (hv₁ : s₁.Valid 2) (honly : B2OnlyEatWalk t)
    (hea : B2AllEatLe u t) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ∀ (curr : CamelState), curr.Valid 2 → curr.pos = s₁.pos + x →
      (∀ z ≤ u, s₁.stocks z ≤ curr.stocks (z + x)) →
      s₁.stomach + r ≤ curr.stomach + (curr.back : ℝ) →
      ∃ (curr' : CamelState) (_t' : CamelTrace 2 curr curr'), curr'.Valid 2 ∧
        curr'.pos = s₂.pos + x ∧ (∀ z ≤ u, s₂.stocks z ≤ curr'.stocks (z + x)) ∧
        s₂.stomach + r ≤ curr'.stomach + (curr'.back : ℝ) := by
  induction t with
  | nil _ => exact fun c hv hp hs hf ↦ ⟨c, .nil c, hv, hp, hs, hf⟩
  | @cons a b c h tr ih =>
    intro curr hv_c hp hstk hfuel; cases h with
    | drop _ _ | pickUp _ _ _ | eatFromBack _ _ => cases honly.1
    | eatFromStock hst1 hs1 =>
      have hcs : 1 ≤ curr.stocks curr.pos := hp ▸ le_trans hs1 (hstk a.pos hea.1)
      have hsub : ∀ cm : CamelState, cm.stocks = curr.stocks - Finsupp.single curr.pos 1 →
          ∀ z ≤ u, (a.stocks - Finsupp.single a.pos 1 : ℝ →₀ ℕ) z ≤ cm.stocks (z + x) :=
        fun cm hcm z hz ↦ by
          rw [hcm]; have hz_le := hstk z hz; by_cases hza : z = a.pos
          · subst hza; rw [← hp] at hz_le ⊢; simp; omega
          · have hz' : z + x ≠ curr.pos := by rw [hp]; intro heq; exact hza (by linarith)
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hza,
              Finsupp.single_eq_of_ne hz', tsub_zero]; exact hz_le
      have hnext : ∃ (cm : CamelState) (_ : CamelTrace 2 curr cm), cm.Valid 2 ∧
          cm.pos = a.pos + x ∧ (∀ z ≤ u, (a.stocks - Finsupp.single a.pos 1 : ℝ →₀ ℕ) z ≤
            cm.stocks (z + x)) ∧ (a.stomach + 1) + r ≤ cm.stomach + (cm.back : ℝ) := by
        rcases le_or_gt curr.stomach 1 with hc1 | hc1
        · let s := CamelStep.eatFromStock (B := 2) curr hc1 hcs
          exact ⟨_, .cons s (.nil _), s.valid hv_c, hp, hsub _ rfl, by dsimp; linarith⟩
        · rcases le_or_gt curr.back 1 with hbk1 | hbk1
          · let s := CamelStep.pickUp (B := 2) curr 1 (by omega) hcs
            exact ⟨_, .cons s (.nil _), s.valid hv_c, hp, hsub _ rfl,
              by dsimp; push_cast; linarith⟩
          · have hbk2 : curr.back = 2 := by have := hv_c.2.2.2.1; omega
            rcases b2_burn_stomach hv_c.1 (δ := curr.stomach - 1) (by linarith) (by linarith)
              with ⟨c1, t1, hc1p, hc1st, hc1bk, hc1stk, _⟩
            let s := CamelStep.eatFromStock (B := 2) c1 (by linarith)
              (by rw [hc1p, hc1stk]; exact hcs)
            exact ⟨_, t1.append (.cons s (.nil _)), s.valid (t1.valid hv_c), hc1p.trans hp,
              hsub _ (by dsimp; rw [hc1p, hc1stk]),
              by dsimp; rw [hc1st, hc1bk, hbk2]; push_cast; linarith [hv₁.2.2.1]⟩
      rcases hnext with ⟨cm, tm, hv_cm, hp_cm, hstk_cm, hfuel_cm⟩
      rcases ih (CamelStep.eatFromStock a hst1 hs1 |>.valid hv₁) honly.2 hea.2 cm hv_cm hp_cm
        hstk_cm hfuel_cm with ⟨curr', t', hv', hp', hstk', hfuel'⟩
      exact ⟨curr', tm.append t', hv', hp', hstk', hfuel'⟩
    | walk x' hx' hd =>
      rcases b2_walk_with_back hv_c (add_nonneg hx' hx0) (by
          rw [hp, add_sub_add_right_eq_sub]; linarith) with ⟨cm, tm, hv_cm, hp_cm, hstk_cm, hsum⟩
      rcases ih (CamelStep.walk a x' hx' hd |>.valid hv₁) honly.2 hea.2 cm hv_cm hp_cm
          (fun z hz ↦ hstk_cm ▸ hstk z hz) (by rw [hsum, hp, add_sub_add_right_eq_sub]; linarith)
        with ⟨curr', t', hv', hp', hstk', hf'⟩
      exact ⟨curr', tm.append t', hv', hp', hstk', hf'⟩

/-- Lemma 3.4, Part 2 (`main.tex:382`): for $n \ge 1$ and $2n \le N \le 2n + 2$, with $N$ bananas
the camel can penetrate $(N - 2n) / (4n - 2)$ miles farther with return than with $2n$ bananas. -/
theorem b2_frac_step_round_trip_le {n : ℕ} (hn : 1 ≤ n) {N c : ℝ}
    (hN1 : 2 * (n : ℝ) ≤ N) (hN2 : N ≤ 2 * (n : ℝ) + 2)
    (hc : CanRoundTrip 2 (2 * (n : ℝ)) c) :
    CanRoundTrip 2 N (c + (N - 2 * (n : ℝ)) / (4 * (n : ℝ) - 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  let x : ℝ := (N - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)
  rw [show (N - 2 * (n : ℝ)) / (4 * (n : ℝ) - 2) = x / 2 by
    rw [show 4 * (n : ℝ) - 2 = (2 * (n : ℝ) - 1) * 2 by ring, ← div_div]]
  rcases eq_or_lt_of_le hN1 with rfl | hN_gt; · simpa [x] using hc
  have hx0 : 0 < x := div_pos (by linarith) hden
  have hx2 : x ≤ 2 := (div_le_iff₀ hden).mpr (by nlinarith)
  rcases hc with ⟨s, t, hs_pos, hc_max⟩
  have hinit_eq : initialState (2 * (n : ℝ)) = initialState ((2 * n : ℕ) : ℝ) :=
    congrArg initialState (by push_cast; ring)
  have hcast_max : ∀ {a b : CamelState} (h : a = b) (tr : CamelTrace 2 a s),
      (h ▸ tr).maxPos = tr.maxPos := fun h _ ↦ by subst h; rfl
  rcases b2ElimLeftCarry (hinit_eq ▸ t) hs_pos with ⟨s', t', hs'_pos, _, hno', hmax'⟩
  have hc_t' : c ≤ t'.maxPos := le_trans hc_max (hcast_max hinit_eq t ▸ hmax')
  rcases b2_prep_to_pos_le hn hN1 hN2 with ⟨tr_prep⟩
  let sx := CamelState.mk x 0 0 (Finsupp.single x (2 * n))
  change CamelTrace 2 (initialState N) sx at tr_prep
  have hv_sx : sx.Valid 2 := tr_prep.valid (initialState_valid 2 (by linarith))
  rcases le_or_gt t'.maxPos (x / 2) with hT_le | hT_gt
  · rcases b2_prepare_shift_start hv_sx rfl (base := 0) (extra := 2 * n) (by simp [sx])
        (need := x) (by linarith) (by
          simp only [sx, zero_add]
          exact le_trans hx2 (by exact_mod_cast (by omega : 2 ≤ 2 * n))) with
      ⟨curr, t_p, hv_c, hcp, hcf, _⟩
    rcases b2_walk_with_back hv_c le_rfl
        (by rw [hcp, zero_sub, abs_neg, abs_of_nonneg hx0.le]; exact hcf) with
      ⟨s_f, t_w, _, hfp, _⟩
    refine ⟨s_f, (tr_prep.append t_p).append t_w, hfp, ?_⟩
    rw [CamelTrace.maxPos_append, CamelTrace.maxPos_append]
    exact le_trans (by linarith) (le_max_of_le_left (le_max_of_le_left tr_prep.right_le_maxPos))
  · rcases b2_split_last_maxPos t' (by linarith) hno' with
      ⟨sc, t_out, t_ret, hsc_p, hsc_bk, hout_max, _, hno_ret⟩
    have hv0_2n : (initialState ((2 * n : ℕ) : ℝ)).Valid 2 :=
      initialState_valid 2 (Nat.cast_nonneg _)
    have hv_sc : sc.Valid 2 := t_out.valid hv0_2n
    have hsc_sup : ∀ z ∈ sc.stocks.support, z ≤ sc.pos := b2_stocks_le_of_maxPos_le t_out
      (fun z hz ↦ by
        simp only [initialState_stocks] at hz
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hz)]; linarith [hv_sc.1])
      (hsc_p ▸ hout_max)
    let u : ℝ := t'.maxPos - x / 2; have hu0 : 0 < u := by dsimp [u]; linarith
    have husc : u < sc.pos := by dsimp [u]; rw [hsc_p]; linarith
    rcases b2_greedy_split_at_u hv_sc t_ret hs'_pos hno_ret hsc_bk hsc_sup hu0.le husc with
      ⟨sm_u, s_mono, _, t_lo, hsm_p, _, hv_sm, hs_mono_p, honly, hea, hsm_stk, _⟩
    rcases b2_split_last_le_aux t_out husc with hall_out |
        ⟨p, q, t_pre, hpq, t_hi, _, hp_le, _, hall_hi, hq_stk, hq_bk, _⟩
    · exact False.elim (by have := hall_out.start; simp at this; linarith)
    have hv_q := hpq.valid (t_pre.valid hv0_2n)
    have hu_st : |u - (truncateState u p).pos| ≤ (truncateState u p).stomach := by
      simp only [truncateState_pos, min_eq_left hp_le, truncateState_stomach,
        abs_of_nonneg (sub_nonneg.mpr hp_le)]; linarith [hv_q.2.1]
    let pw := CamelState.mk u ((truncateState u p).stomach - |u - (truncateState u p).pos|)
      (truncateState u p).back (truncateState u p).stocks
    let s_out_u := CamelState.mk pw.pos pw.stomach (pw.back - p.back)
      (pw.stocks + Finsupp.single pw.pos p.back)
    have hs_out_st : s_out_u.stomach = p.stomach - (u - p.pos) := by
      dsimp [s_out_u, pw]; rw [min_eq_left hp_le, abs_of_nonneg (sub_nonneg.mpr hp_le)]
    let t_to_out_u := (truncateState_initialState hu0.le ▸
      truncateTrace hu0.le hv0_2n t_pre).append (.cons (.walk (truncateState u p) u hu0.le hu_st)
        (.cons (.drop pw p.back (by simp [pw])) (.nil s_out_u)))
    have hstk_lt : ∀ z < u, s_out_u.stocks z = sc.stocks z := fun z hz ↦ by
      simp only [s_out_u, pw, truncateState_stocks, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (ne_of_lt hz), add_zero]
      rw [b2_mapDomain_min_lt p.stocks hz, ← DFunLike.congr_fun hq_stk z,
        b2_stocks_eq_of_traceAll_gt t_hi hall_hi z hz.le]
    let extra_u : ℕ := sc.stocks.sum (fun v k ↦ if u < v then k else 0) + t_hi.eatenCount
    have hstk_u : s_out_u.stocks u = sc.stocks u + extra_u := by
      simp only [s_out_u, pw, truncateState_stocks, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, b2_mapDomain_min_eq]
      have hban := t_hi.totalBananas_sub_eatenCount
      simp only [CamelState.totalBananas_def, CamelState.totalStocks_def, hsc_bk, hq_bk, hq_stk,
        zero_add] at hban
      have := b2_sum_split_lt sc.stocks u; have := b2_sum_split_lt p.stocks u
      have := b2_sum_peel sc.stocks (fun v ↦ u ≤ v) (fun v ↦ u < v) u
        (fun z ↦ by rw [le_iff_eq_or_lt, eq_comm]) (lt_irrefl _)
      have := b2_sum_eq_of_agree p.stocks sc.stocks (fun v ↦ v < u) fun v hv ↦ by
        rw [← DFunLike.congr_fun hq_stk v, b2_stocks_eq_of_traceAll_gt t_hi hall_hi v hv.le]
      dsimp only [extra_u]; omega
    have hfuel_need : sm_u.stomach + x ≤ s_out_u.stomach + (extra_u : ℝ) := by
      have htf := t_hi.totalFuel_eq; simp only [CamelState.totalFuel_def] at htf
      have hbanR : (sc.totalBananas : ℝ) + (t_hi.eatenCount : ℝ) = (q.totalBananas : ℝ) := by
        exact_mod_cast t_hi.totalBananas_sub_eatenCount
      have hwd : sc.pos - q.pos ≤ t_hi.walkDist :=
        le_trans (le_abs_self _) (abs_sub_comm q.pos sc.pos ▸ t_hi.end_sub_start_le_walkDist)
      have hS_real : ((sc.stocks.sum fun v k ↦ if u < v then k else 0 : ℕ) : ℝ) =
          sc.stocks.sum (fun z n ↦ if u < z then (n : ℝ) else 0) := by
        simp only [Finsupp.sum, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      have hgap : sc.pos - u = x / 2 := by dsimp [u]; rw [hsc_p]; ring
      dsimp only [extra_u]; push_cast; linarith
    have hsx_sh : b2ShiftState x (initialState ((2 * n : ℕ) : ℝ)) = sx := by
      ext y <;> simp only [sx, b2ShiftState_pos, b2ShiftState_stomach, b2ShiftState_back,
        b2ShiftState_stocks, initialState_pos, initialState_stomach, initialState_back,
        initialState_stocks, Nat.floor_natCast, zero_add, sub_self, Finsupp.mapDomain_single]
    let tr_sh : CamelTrace 2 sx (b2ShiftState x s_out_u) :=
      hsx_sh ▸ b2ShiftTrace hx0.le t_to_out_u
    let s_sh := b2ShiftState x s_out_u
    have hv_sh : s_sh.Valid 2 := (tr_prep.append tr_sh).valid (initialState_valid 2 (by linarith))
    have hsh_stk : s_sh.stocks s_sh.pos = sm_u.stocks u + extra_u := by
      dsimp [s_sh]; rw [show s_out_u.pos = u from rfl, Finsupp.mapDomain_apply_of_injective
        (add_left_injective x) s_out_u.stocks u, hstk_u, hsm_stk u le_rfl]
    rcases b2_prepare_shift_start hv_sh (by simp [s_sh, s_out_u, pw]) hsh_stk
        (by linarith [hv_sm.2.2.1]) hfuel_need with
      ⟨curr₀, tr_p0, hv_c0, hc0_p, hc0_fuel, hc0_base, hc0_oth⟩
    have hc0_stk : ∀ z ≤ u, sm_u.stocks z ≤ curr₀.stocks (z + x) := fun z hz ↦ by
      rcases eq_or_lt_of_le hz with rfl | hzu
      · simpa [hc0_p, s_sh, show s_out_u.pos = u from rfl] using hc0_base
      · rw [hc0_oth (z + x) (by simp [s_sh, show s_out_u.pos = u from rfl]; linarith)]
        dsimp [s_sh]; rw [Finsupp.mapDomain_apply_of_injective (add_left_injective x)
          s_out_u.stocks z, hstk_lt z hzu, hsm_stk z hzu.le]
    rcases b2_simulate_shift hx0.le t_lo hv_sm honly hea hx0.le hx2 curr₀ hv_c0
        (hc0_p.trans (by simp [s_sh, show s_out_u.pos = u from rfl, hsm_p])) hc0_stk hc0_fuel
      with ⟨curr₁, tr_sim, hv_c1, hc1_p, _, hc1_fuel⟩
    have hst_mono : 0 ≤ s_mono.stomach := (t_lo.valid hv_sm).2.1
    rcases b2_walk_with_back hv_c1 le_rfl (by
        rw [hc1_p, hs_mono_p, zero_add, zero_sub, abs_neg, abs_of_nonneg hx0.le]; linarith)
      with ⟨s_fin, tr_end, _, hs_fin_p, _, _⟩
    refine ⟨s_fin, ((tr_prep.append tr_sh).append tr_p0).append (tr_sim.append tr_end),
      hs_fin_p, ?_⟩
    rw [CamelTrace.maxPos_append, CamelTrace.maxPos_append]
    exact le_trans (by simp [show s_out_u.pos = u from rfl, u]; linarith)
      (le_max_of_le_left (le_max_left _ _ |>.trans' (tr_prep.append tr_sh).right_le_maxPos))

end Papers.arxiv_2404_02828
