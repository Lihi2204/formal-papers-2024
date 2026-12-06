module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.TutteHarmonic

/-!
# Non-Degeneracy of Tutte Harmonic Embeddings (No Zero Edges or `180°` Corners)

Proves the cyclic four-alternation lower bound (`four_le_cycle_transitions_of_alt4`), generic
outer-polygon directional perturbation (`exists_pos_perturb_generic_outer`), non-vanishing of all
edge lengths (`tuttePos_adj_ne`), and absence of `180°` antipodal corners
(`tuttePos_no_antipodal_corner`) in a Tutte harmonic embedding of a `3`-connected planar map.
-/

public section

open SimpleGraph Equiv Equiv.Perm Finset Set

namespace Papers.arxiv_2410_12083

section TutteNoDegeneracy

variable {V : Type*}

/-! ### 1. Cyclic Four-Alternation Lower Bound and Generic Perturbation -/

/-- Discrete intermediate value theorem on a finite interval `[a, b]` of `ℕ` for a `Bool`
function: if `g a ≠ g b` and `a < b`, then there exists `j ∈ [a, b)` with `g (j + 1) ≠ g j`. -/
lemma exists_bool_transition_Ico (g : ℕ → Bool) {a b : ℕ} (hab : a < b) (hne : g a ≠ g b) :
    ∃ j : ℕ, a ≤ j ∧ j < b ∧ g (j + 1) ≠ g j := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hlast : g (b + 1) ≠ g b
    · exact ⟨b, by omega, by omega, hlast⟩
    · push Not at hlast
      have hab' : a < b := by
        by_contra hge
        have : a = b := by omega
        subst this; exact hne hlast.symm
      obtain ⟨j, hj1, hj2, hjne⟩ := ih hab' (by rw [← hlast]; exact hne)
      exact ⟨j, hj1, by omega, hjne⟩

/-- Four elements in cyclic order on a finite orbit of `σ : Perm X` with alternating `Bool`
values force at least `4` transitions along that orbit. -/
lemma four_le_cycle_transitions_of_alt4 {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Perm X) (f : X → Bool) (a : X)
    {k₁ k₂ k₃ : ℕ} (h01 : 0 < k₁) (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (h3L : k₃ < Function.minimalPeriod σ a)
    (h02 : f a = f ((σ ^ k₂) a)) (h13 : f ((σ ^ k₁) a) = f ((σ ^ k₃) a))
    (hne : f a ≠ f ((σ ^ k₁) a)) :
    4 ≤ (Finset.univ.filter fun z : X ↦ σ.SameCycle z a ∧ f (σ z) ≠ f z).card := by
  let L := Function.minimalPeriod σ a
  let g : ℕ → Bool := fun k ↦ f ((σ ^ k) a)
  have hgL : g L = g 0 := by
    simp only [g, pow_zero, Perm.one_apply]
    have hper : (σ ^ L) a = a := by
      change σ^[Function.minimalPeriod σ a] a = a
      exact Function.iterate_minimalPeriod
    rw [hper]
  have hg01 : g 0 ≠ g k₁ := by simpa [g] using hne
  have hg12 : g k₁ ≠ g k₂ := by simpa [g, h02] using hne.symm
  have hg23 : g k₂ ≠ g k₃ := by simpa [g, h02, h13] using hne
  have hg3L : g k₃ ≠ g L := by rw [hgL]; simpa [g, h13] using hne.symm
  obtain ⟨j₀, hj₀_lo, hj₀_hi, htr₀⟩ := exists_bool_transition_Ico g h01 hg01
  obtain ⟨j₁, hj₁_lo, hj₁_hi, htr₁⟩ := exists_bool_transition_Ico g h12 hg12
  obtain ⟨j₂, hj₂_lo, hj₂_hi, htr₂⟩ := exists_bool_transition_Ico g h23 hg23
  obtain ⟨j₃, hj₃_lo, hj₃_hi, htr₃⟩ := exists_bool_transition_Ico g h3L hg3L
  have hinj : ∀ {r s : ℕ}, r < L → s < L → (σ ^ r) a = (σ ^ s) a → r = s := by
    intro r s hr hs heq
    by_contra hne_rs
    wlog hlt : r < s generalizing r s
    · exact this hs hr heq.symm (Ne.symm hne_rs) (by omega)
    have hper : Function.IsPeriodicPt σ (s - r) a := by
      change (σ ^ (s - r)) a = a
      have h1 : (σ ^ r) ((σ ^ (s - r)) a) = (σ ^ r) a := by
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
      exact (σ ^ r).injective h1
    have hle : L ≤ s - r := hper.minimalPeriod_le (by omega)
    omega
  let S : Finset X := {(σ ^ j₀) a, (σ ^ j₁) a, (σ ^ j₂) a, (σ ^ j₃) a}
  have hmem : ∀ j : ℕ, g (j + 1) ≠ g j →
      (σ ^ j) a ∈ Finset.univ.filter fun z : X ↦ σ.SameCycle z a ∧ f (σ z) ≠ f z := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact ((sameCycle_iff_exists_nat_pow_of_finite σ a _).mpr ⟨j, rfl⟩).symm
    · simpa [g, pow_succ', Perm.mul_apply] using hj
  have hsub : S ⊆ Finset.univ.filter fun z : X ↦ σ.SameCycle z a ∧ f (σ z) ≠ f z := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hmem j₀ htr₀
    · exact hmem j₁ htr₁
    · exact hmem j₂ htr₂
    · exact hmem j₃ htr₃
  have hcard : S.card = 4 := by
    have h01' : (σ ^ j₀) a ≠ (σ ^ j₁) a := fun h ↦ by have := hinj (by omega) (by omega) h; omega
    have h02' : (σ ^ j₀) a ≠ (σ ^ j₂) a := fun h ↦ by have := hinj (by omega) (by omega) h; omega
    have h03' : (σ ^ j₀) a ≠ (σ ^ j₃) a := fun h ↦ by have := hinj (by omega) (by omega) h; omega
    have h12' : (σ ^ j₁) a ≠ (σ ^ j₂) a := fun h ↦ by have := hinj (by omega) (by omega) h; omega
    have h13' : (σ ^ j₁) a ≠ (σ ^ j₃) a := fun h ↦ by have := hinj (by omega) (by omega) h; omega
    have h23' : (σ ^ j₂) a ≠ (σ ^ j₃) a := fun h ↦ by have := hinj (by omega) (by omega) h; omega
    rw [Finset.card_insert_of_notMem (by simp [h01', h02', h03']),
      Finset.card_insert_of_notMem (by simp [h12', h13']),
      Finset.card_insert_of_notMem (by simp [h23']),
      Finset.card_singleton]
  calc 4 = S.card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Four cyclically alternating outgoing darts at vertex `v` force `4 ≤ vertexSignChanges M x v`. -/
lemma four_le_vertexSignChanges_of_alt4 [Fintype V] {H : SimpleGraph V}
    (M : PlanarMap H) (x : V → ℝ) (d₀ : H.Dart)
    {k₁ k₂ k₃ : ℕ} (h01 : 0 < k₁) (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (h3L : k₃ < Function.minimalPeriod M.rot d₀)
    (h02 : decide (x d₀.fst < x d₀.snd) =
      decide (x ((M.rot ^ k₂) d₀).fst < x ((M.rot ^ k₂) d₀).snd))
    (h13 : decide (x ((M.rot ^ k₁) d₀).fst < x ((M.rot ^ k₁) d₀).snd) =
      decide (x ((M.rot ^ k₃) d₀).fst < x ((M.rot ^ k₃) d₀).snd))
    (hne : decide (x d₀.fst < x d₀.snd) ≠
      decide (x ((M.rot ^ k₁) d₀).fst < x ((M.rot ^ k₁) d₀).snd)) :
    4 ≤ vertexSignChanges M x d₀.fst := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  let f : H.Dart → Bool := fun d ↦ decide (x d.fst < x d.snd)
  have h4 := four_le_cycle_transitions_of_alt4 M.rot f d₀ h01 h12 h23 h3L h02 h13 hne
  refine h4.trans (Finset.card_le_card fun d hd ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  have hfst : d.fst = d₀.fst := by
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow_of_finite M.rot d d₀).mp hd.1
    have hpow : ∀ n : ℕ, ∀ e : H.Dart, ((M.rot ^ n) e).fst = e.fst := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro e; rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
    rw [← hpow k d, hk]
  exact ⟨hfst, hd.2.symm⟩

/-- Four cyclically alternating darts on a face orbit force `4 ≤ faceExtrema M x d₀`. -/
lemma four_le_faceExtrema_of_alt4 [Fintype V] {H : SimpleGraph V}
    (M : PlanarMap H) (x : V → ℝ) (d₀ : H.Dart)
    {k₁ k₂ k₃ : ℕ} (h01 : 0 < k₁) (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (h3L : k₃ < faceLen M d₀)
    (h02 : decide (x d₀.fst < x d₀.snd) =
      decide (x ((M.facePerm ^ k₂) d₀).fst < x ((M.facePerm ^ k₂) d₀).snd))
    (h13 : decide (x ((M.facePerm ^ k₁) d₀).fst < x ((M.facePerm ^ k₁) d₀).snd) =
      decide (x ((M.facePerm ^ k₃) d₀).fst < x ((M.facePerm ^ k₃) d₀).snd))
    (hne : decide (x d₀.fst < x d₀.snd) ≠
      decide (x ((M.facePerm ^ k₁) d₀).fst < x ((M.facePerm ^ k₁) d₀).snd)) :
    4 ≤ faceExtrema M x d₀ := by
  classical
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  let f : H.Dart → Bool := fun d ↦ decide (x d.fst < x d.snd)
  have h4 := four_le_cycle_transitions_of_alt4 M.facePerm f d₀ h01 h12 h23 h3L h02 h13 hne
  refine h4.trans (Finset.card_le_card fun d hd ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
  exact ⟨hd.1, hd.2.symm⟩

/-- Distinct vertices of a strictly convex polygon map to distinct complex points. -/
lemma strictConvexPoly_injOn {ν : V → ℂ} {L : List V} (hL : IsStrictConvexPoly ν L)
    {a b : V} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : ν a ≠ ν b := by
  intro heq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hlen : 3 ≤ L.length := hL.1
  let fi : Fin L.length := ⟨i, hi⟩
  let fj : Fin L.length := ⟨j, hj⟩
  have hij : fj ≠ fi := fun h ↦ by
    have : j = i := congrArg Fin.val h
    exact hab (by subst this; rfl)
  by_cases hnext : j = (i + 1) % L.length
  · have hnz := hL.edge_ne_zero fi
    have hsub : ν (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) - ν L[i] = 0 := by
      have : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[j] := by congr 1; exact hnext.symm
      rw [this, ← heq, sub_self]
    exact hnz hsub
  · have hpos := hL.2.2 fi fj hij hnext
    rw [← heq, sub_self, cross2D_zero_right] at hpos
    exact lt_irrefl 0 hpos

/-- Given linearly independent `ξ₀, η : ℂ` (`cross2D ξ₀ η ≠ 0`), a finite set `S : Finset ℂ` of
vectors with `0 < cross2D ξ₀ z`, and a strictly convex outer polygon, there exists `t > 0` such
that `ξ = ξ₀ + t • η` is nonzero, preserves `0 < cross2D ξ z` for all `z ∈ S`, and separates all
distinct vertices of `outer`. -/
lemma exists_pos_perturb_generic_outer {outer : List V} {ν₀ : V → ℂ}
    (hout_conv : IsStrictConvexPoly ν₀ outer) {ξ₀ η : ℂ} (hindep : cross2D ξ₀ η ≠ 0)
    (S : Finset ℂ) (hS : ∀ z ∈ S, 0 < cross2D ξ₀ z) :
    ∃ t : ℝ, 0 < t ∧
      ξ₀ + t • η ≠ 0 ∧
      (∀ z ∈ S, 0 < cross2D (ξ₀ + t • η) z) ∧
      (∀ a ∈ outer, ∀ b ∈ outer, a ≠ b →
        cross2D (ξ₀ + t • η) (ν₀ a) ≠ cross2D (ξ₀ + t • η) (ν₀ b)) := by
  classical
  -- Step 1: pick ε > 0 so that for all t ∈ (0, ε), cross2D (ξ₀ + t • η) z > 0 for all z ∈ S.
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (0 : ℝ) ε, ∀ z ∈ S, 0 < cross2D (ξ₀ + t • η) z := by
    have hbound : ∀ z ∈ S, ∃ ε_z > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε_z, 0 < cross2D (ξ₀ + t • η) z := by
      intro z hz
      have hpos := hS z hz
      refine ⟨cross2D ξ₀ z / (|cross2D η z| + 1), by positivity, fun t ht ↦ ?_⟩
      rw [cross2D_add_left, cross2D_smul_left]
      have h1 : t * (-cross2D η z) ≤ t * (|cross2D η z| + 1) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt ht.1)
        linarith [neg_le_abs (cross2D η z)]
      have h2 : t * (|cross2D η z| + 1) < cross2D ξ₀ z := by
        have hden : 0 < |cross2D η z| + 1 := by positivity
        exact (lt_div_iff₀ hden).mp ht.2
      linarith
    by_cases hSne : S.Nonempty
    · let εfun : ℂ → ℝ := fun z ↦ if h : z ∈ S then Classical.choose (hbound z h) else 1
      let ε := S.inf' hSne εfun
      have hε_pos : 0 < ε := by
        rw [Finset.lt_inf'_iff]
        intro z hz
        simp only [εfun, dite_eq_left hz]
        exact (Classical.choose_spec (hbound z hz)).1
      refine ⟨ε, hε_pos, fun t ht z hz ↦ ?_⟩
      have hle : ε ≤ εfun z := Finset.inf'_le εfun hz
      simp only [εfun, dite_eq_left hz] at hle
      exact (Classical.choose_spec (hbound z hz)).2 t ⟨ht.1, lt_of_lt_of_le ht.2 hle⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨1, zero_lt_one, fun _ _ _ hz ↦ (by simp [hSne] at hz)⟩
  obtain ⟨ε, hε_pos, hε_spec⟩ := hε
  -- Step 2: for each distinct pair `(a, b)` on `outer`, at most one `t` makes
  -- `cross2D (ξ₀ + t • η) (ν₀ a - ν₀ b) = 0`.
  let bad : Set ℝ :=
    {t : ℝ | ∃ a ∈ outer, ∃ b ∈ outer, a ≠ b ∧
      cross2D (ξ₀ + t • η) (ν₀ a) = cross2D (ξ₀ + t • η) (ν₀ b)}
  have hbad_fin : bad.Finite := by
    let pairs : Finset (V × V) :=
      (outer.toFinset ×ˢ outer.toFinset).filter fun p ↦ p.1 ≠ p.2
    have hsub : bad ⊆ ⋃ p ∈ (pairs : Set (V × V)),
        {t : ℝ | cross2D (ξ₀ + t • η) (ν₀ p.1 - ν₀ p.2) = 0} := by
      intro t ⟨a, ha, b, hb, hab, heq⟩
      refine Set.mem_iUnion₂.mpr ⟨(a, b), ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb⟩, hab⟩)
      · change cross2D (ξ₀ + t • η) (ν₀ a - ν₀ b) = 0
        rw [cross2D_sub_right, heq, sub_self]
    refine (pairs.finite_toSet.biUnion fun p hp ↦ ?_).subset hsub
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have ha : p.1 ∈ outer := List.mem_toFinset.mp (Finset.mem_product.mp hp'.1).1
    have hb : p.2 ∈ outer := List.mem_toFinset.mp (Finset.mem_product.mp hp'.1).2
    have hne_pt : ν₀ p.1 - ν₀ p.2 ≠ 0 :=
      sub_ne_zero.mpr (strictConvexPoly_injOn hout_conv ha hb hp'.2)
    by_cases hη0 : cross2D η (ν₀ p.1 - ν₀ p.2) = 0
    · have hξ0 : cross2D ξ₀ (ν₀ p.1 - ν₀ p.2) ≠ 0 := by
        intro h0
        have hlin := cross2D_linear_comb (u := ξ₀) (v := η) (w := ν₀ p.1 - ν₀ p.2) hindep
        simp only [show cross2D (ν₀ p.1 - ν₀ p.2) η = 0 by rw [cross2D_skew, hη0, neg_zero],
          h0, zero_div, zero_smul, add_zero] at hlin
        exact hne_pt hlin
      have hemp : {t : ℝ | cross2D (ξ₀ + t • η) (ν₀ p.1 - ν₀ p.2) = 0} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [cross2D_add_left, cross2D_smul_left, hη0, mul_zero, add_zero]; exact hξ0
      rw [hemp]; exact Set.finite_empty
    · have hsub1 : {t : ℝ | cross2D (ξ₀ + t • η) (ν₀ p.1 - ν₀ p.2) = 0} ⊆
          {-cross2D ξ₀ (ν₀ p.1 - ν₀ p.2) / cross2D η (ν₀ p.1 - ν₀ p.2)} := by
        intro t ht
        change cross2D (ξ₀ + t • η) (ν₀ p.1 - ν₀ p.2) = 0 at ht
        rw [cross2D_add_left, cross2D_smul_left] at ht
        rw [Set.mem_singleton_iff, eq_div_iff hη0]
        linarith
      exact (Set.finite_singleton _).subset hsub1
  have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε_pos
  obtain ⟨t, ht_Ioo, ht_not_bad⟩ := (hinf.sdiff hbad_fin).nonempty
  refine ⟨t, ht_Ioo.1, ?_, hε_spec t ht_Ioo, ?_⟩
  · intro h0
    have hcr : cross2D (ξ₀ + t • η) η = 0 := by rw [h0, cross2D_zero_left]
    rw [cross2D_add_left, cross2D_smul_left, cross2D_self, mul_zero, add_zero] at hcr
    exact hindep hcr
  · intro a ha b hb hab heq
    exact ht_not_bad ⟨a, ha, b, hb, hab, heq⟩

/-- Complex `90°` counterclockwise rotation `I * w` satisfies `cross2D w (I * w) > 0`
for `w ≠ 0`. -/
lemma cross2D_I_mul_pos {w : ℂ} (hw : w ≠ 0) : 0 < cross2D w (Complex.I * w) := by
  rw [cross2D_I_mul_right]
  exact Complex.normSq_pos.mpr hw

/-- `cross2D (-I * a) b = a.re * b.re + a.im * b.im`. -/
lemma cross2D_neg_I_mul (a b : ℂ) :
    cross2D (-(Complex.I * a)) b = a.re * b.re + a.im * b.im := by
  simp only [cross2D_def, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Given two nonzero complex vectors `q₁, q₂` that are not negative scalar multiples of each
other, there exists a vector `ξ` with `0 < cross2D ξ q₁` and `0 < cross2D ξ q₂`. -/
lemma exists_cross2D_pos_pair {q₁ q₂ : ℂ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hnot_anti : ¬ ∃ lam : ℝ, 0 < lam ∧ q₂ = (-lam) • q₁) :
    ∃ ξ : ℂ, ξ ≠ 0 ∧ 0 < cross2D ξ q₁ ∧ 0 < cross2D ξ q₂ := by
  let a : ℂ := ‖q₂‖ • q₁ + ‖q₁‖ • q₂
  let ξ : ℂ := -(Complex.I * a)
  have hnorm1 : 0 < ‖q₁‖ := norm_pos_iff.mpr hq₁
  have hnorm2 : 0 < ‖q₂‖ := norm_pos_iff.mpr hq₂
  have hcs : (q₁.re * q₂.re + q₁.im * q₂.im) ^ 2 + (cross2D q₁ q₂) ^ 2 =
      ‖q₁‖ ^ 2 * ‖q₂‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, cross2D_def]
    ring
  have hdot_gt : -(‖q₁‖ * ‖q₂‖) < q₁.re * q₂.re + q₁.im * q₂.im := by
    have hle : -(‖q₁‖ * ‖q₂‖) ≤ q₁.re * q₂.re + q₁.im * q₂.im := by
      nlinarith [hcs, sq_nonneg (cross2D q₁ q₂), mul_pos hnorm1 hnorm2]
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hcr0 : cross2D q₁ q₂ = 0 := by
      have hsq : cross2D q₁ q₂ ^ 2 = 0 := by
        rw [← heq] at hcs
        linarith
      exact sq_eq_zero_iff.mp hsq
    obtain ⟨t, ht⟩ := (cross2D_eq_zero_iff_exists_smul hq₁).mp hcr0
    have hdot_t : q₁.re * q₂.re + q₁.im * q₂.im = t * ‖q₁‖ ^ 2 := by
      rw [ht, Complex.real_smul, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have ht_neg : t < 0 := by nlinarith [sq_pos_of_pos hnorm1, mul_pos hnorm1 hnorm2]
    exact hnot_anti ⟨-t, by linarith, by rw [neg_neg]; exact ht⟩
  have h1 : 0 < cross2D ξ q₁ := by
    rw [cross2D_neg_I_mul]
    have hexp : a.re * q₁.re + a.im * q₁.im =
        ‖q₁‖ * (‖q₁‖ * ‖q₂‖ + (q₁.re * q₂.re + q₁.im * q₂.im)) := by
      have hsq1 : q₁.re * q₁.re + q₁.im * q₁.im = ‖q₁‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [a]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    rw [hexp]; exact mul_pos hnorm1 (by linarith)
  have h2 : 0 < cross2D ξ q₂ := by
    rw [cross2D_neg_I_mul]
    have hexp : a.re * q₂.re + a.im * q₂.im =
        ‖q₂‖ * (‖q₁‖ * ‖q₂‖ + (q₁.re * q₂.re + q₁.im * q₂.im)) := by
      have hsq2 : q₂.re * q₂.re + q₂.im * q₂.im = ‖q₂‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [a]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    rw [hexp]; exact mul_pos hnorm2 (by linarith)
  have hξ : ξ ≠ 0 := fun h0 ↦ by rw [h0, cross2D_zero_left] at h1; exact lt_irrefl 0 h1
  exact ⟨ξ, hξ, h1, h2⟩

/-- Helper: given `v ≠ u` in a finite type `V`, build an injective tie-breaker `tie : V → ℝ`
with `tie v < tie u`. -/
lemma exists_injective_tie_lt [Finite V] {v u : V} (hvu : v ≠ u) :
    ∃ tie : V → ℝ, Function.Injective tie ∧ tie v < tie u := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let tie : V → ℝ := fun w ↦
    if w = v then -1 else if w = u then (Fintype.card V : ℝ) + 1 else (e w : ℝ)
  refine ⟨tie, ?_, ?_⟩
  · intro a b hab
    dsimp only [tie] at hab
    by_cases hav : a = v <;> by_cases hbv : b = v
    · exact hav.trans hbv.symm
    · simp only [hav, hbv, ↓reduceIte] at hab
      split_ifs at hab with hbu
      · have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _; linarith
      · have : (0 : ℝ) ≤ ((e b : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
    · simp only [hav, hbv, ↓reduceIte] at hab
      split_ifs at hab with hau
      · have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _; linarith
      · have : (0 : ℝ) ≤ ((e a : ℕ) : ℝ) := Nat.cast_nonneg _; linarith
    · simp only [hav, hbv, ↓reduceIte] at hab
      by_cases hau : a = u <;> by_cases hbu : b = u
      · exact hau.trans hbu.symm
      · simp only [hau, hbu, ↓reduceIte] at hab
        have hlt : ((e b : ℕ) : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (e b).isLt
        linarith
      · simp only [hau, hbu, ↓reduceIte] at hab
        have hlt : ((e a : ℕ) : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (e a).isLt
        linarith
      · simp only [hau, hbu, ↓reduceIte] at hab
        have hnat : (e a : ℕ) = (e b : ℕ) := Nat.cast_injective hab
        exact e.injective (Fin.ext hnat)
  · simp only [tie, ↓reduceIte, hvu.symm]
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    linarith

/-- Helper: given any finite type `V`, there exists an injective function `V → ℝ`. -/
lemma exists_injective_real [Finite V] : ∃ tie : V → ℝ, Function.Injective tie := by
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨fun w ↦ (e w : ℝ), fun a b h ↦ e.injective (Fin.ext (Nat.cast_injective h))⟩

/-! ### 2. Excluding Zero-Length Edges and `180°` Corners -/

/-- Helper: in `M.rot`-orbit of `d₀`, for any `d` with `d.fst = d₀.fst`, there is a unique index
`k < Function.minimalPeriod M.rot d₀` such that `(M.rot ^ k) d₀ = d`. -/
lemma exists_rot_pow_lt [Finite V] {H : SimpleGraph V} (M : PlanarMap H)
    {d₀ d : H.Dart} (hfst : d.fst = d₀.fst) :
    ∃ k < Function.minimalPeriod M.rot d₀, (M.rot ^ k) d₀ = d := by
  have : Finite H.Dart := M.finite_dart
  have hsc : M.rot.SameCycle d₀ d := M.sameCycle_of_fst_eq d₀ d hfst.symm
  obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow_of_finite M.rot d₀ d).mp hsc
  have hpos : 0 < Function.minimalPeriod M.rot d₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm_of_finite M.rot d₀)
  refine ⟨m % Function.minimalPeriod M.rot d₀, Nat.mod_lt _ hpos, ?_⟩
  have hmod : (M.rot ^ (m % Function.minimalPeriod M.rot d₀)) d₀ = (M.rot ^ m) d₀ := by
    change M.rot^[m % Function.minimalPeriod M.rot d₀] d₀ = M.rot^[m] d₀
    exact Function.iterate_mod_minimalPeriod_eq
  rw [hmod, hm]

/-- **No Zero-Length Edges**: in a Tutte embedding of a `3`-connected planar map, adjacent
vertices always receive distinct positions (`ν u ≠ ν v`). -/
theorem tuttePos_adj_ne [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    {u v : V} (huv : H.Adj u v) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    ν u ≠ ν v := by
  classical
  dsimp only
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hν_eq : ∀ w ∈ outer, ν w = ν₀ w := fun w hw ↦ tuttePos_eq_of_mem H hconn outer hout_ne ν₀ hw
  have hconv_ν : IsStrictConvexPoly ν outer := by
    refine ⟨hout_conv.1, hout_conv.2.1, fun i j h1 h2 ↦ ?_⟩
    rw [hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _)]
    exact hout_conv.2.2 i j h1 h2
  intro heq
  -- First show u ∉ outer (since ν is injective on outer, and interior vertices lie in polyOpen).
  have hu_not_out : u ∉ outer := by
    intro hu_out
    by_cases hv_out : v ∈ outer
    · exact strictConvexPoly_injOn hconv_ν hu_out hv_out huv.ne heq
    · have hv_open : ν v ∈ polyOpen ν outer := tuttePos_mem_polyOpen h3 hout_cyc hout_conv hv_out
      rw [← heq] at hv_open
      exact hconv_ν.vertex_notMem_polyOpen hu_out hv_open
  -- Look at the M.rot-orbit of d_v = (u → v).
  let d_v : H.Dart := ⟨(u, v), huv⟩
  let L := Function.minimalPeriod M.rot d_v
  have hL_pos : 0 < L := by
    have : Finite H.Dart := M.finite_dart
    exact Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm_of_finite M.rot d_v)
  have hpow_fst : ∀ k : ℕ, ((M.rot ^ k) d_v).fst = u := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  -- Non-collapsing neighbor indices k ∈ (0, L) where ν ((M.rot ^ k) d_v).snd ≠ ν u.
  let nonP : Finset ℕ := (Finset.Ioo 0 L).filter fun k ↦ ν ((M.rot ^ k) d_v).snd ≠ ν u
  have hnonP_ne : nonP.Nonempty := by
    obtain ⟨⟨w₁, huw₁, hgt⟩, -⟩ :=
      tuttePos_exists_neighbors_both_sides h3 M hout_cyc hout_conv (ξ := 1) one_ne_zero hu_not_out
    let d₁ : H.Dart := ⟨(u, w₁), huw₁⟩
    obtain ⟨k, hkL, hk_eq⟩ := exists_rot_pow_lt M (d₀ := d_v) (d := d₁) rfl
    have hne_pt : ν w₁ ≠ ν u := fun h ↦ by
      change cross2D 1 (ν u) < cross2D 1 (ν w₁) at hgt
      rw [h] at hgt; exact lt_irrefl _ hgt
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      subst this
      have hk_snd : v = w₁ := congrArg (fun e : H.Dart ↦ e.snd) hk_eq
      exact hne_pt (hk_snd ▸ heq.symm)
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk_pos, hkL⟩, ?_⟩⟩
    rwa [hk_eq]
  let k₂ := nonP.min' hnonP_ne
  let k₁ := nonP.max' hnonP_ne
  have hk₂_mem := Finset.mem_filter.mp (Finset.min'_mem nonP hnonP_ne)
  have hk₁_mem := Finset.mem_filter.mp (Finset.max'_mem nonP hnonP_ne)
  have hk₂_Ioo := Finset.mem_Ioo.mp hk₂_mem.1
  have hk₁_Ioo := Finset.mem_Ioo.mp hk₁_mem.1
  have hk₂_le_k₁ : k₂ ≤ k₁ := Finset.min'_le nonP k₁ (Finset.max'_mem nonP hnonP_ne)
  let d₂ := (M.rot ^ k₂) d_v
  let d₁ := (M.rot ^ k₁) d_v
  let q₂ := ν d₂.snd - ν u
  let q₁ := ν d₁.snd - ν u
  have hq₂_ne : q₂ ≠ 0 := sub_ne_zero.mpr hk₂_mem.2
  have hq₁_ne : q₁ ≠ 0 := sub_ne_zero.mpr hk₁_mem.2
  -- Notice every index k ∈ (0, k₂) ∪ (k₁, L) maps to ν u!
  have hbetween_k₂ : ∀ k : ℕ, 0 < k → k < k₂ → ν ((M.rot ^ k) d_v).snd = ν u := by
    intro k hk0 hkk2
    by_contra hne
    have hmem : k ∈ nonP := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0, by omega⟩, hne⟩
    have := Finset.min'_le nonP k hmem
    omega
  have hbetween_k₁ : ∀ k : ℕ, k₁ < k → k < L → ν ((M.rot ^ k) d_v).snd = ν u := by
    intro k hk1k hkL
    by_contra hne
    have hmem : k ∈ nonP := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hkL⟩, hne⟩
    have := Finset.le_max' nonP k hmem
    omega
  -- Split into Subcase B (q₂ = -λ • q₁) vs Subcase A (otherwise).
  by_cases hanti : ∃ lam : ℝ, 0 < lam ∧ q₂ = (-lam) • q₁
  · -- Subcase B: q₂ = -lam • q₁ (so in particular k₂ < k₁!).
    obtain ⟨lam, hlam, hq₂_eq⟩ := hanti
    have hk₂_lt_k₁ : k₂ < k₁ := by
      refine lt_of_le_of_ne hk₂_le_k₁ fun hEq ↦ ?_
      have hqeq : q₂ = q₁ := by simp [q₁, q₂, d₁, d₂, hEq]
      rw [hqeq] at hq₂_eq
      have h0 : (1 + lam) • q₁ = 0 := by
        calc (1 + lam) • q₁ = q₁ + lam • q₁ := add_smul 1 lam q₁ |>.trans (by simp)
          _ = (-lam) • q₁ + lam • q₁ := by nth_rw 1 [hq₂_eq]
          _ = 0 := by rw [neg_smul, neg_add_cancel]
      rcases smul_eq_zero.mp h0 with h1 | h2
      · linarith
      · exact hq₁_ne h2
    -- By non-collinearity along ξ₀ = q₁, u has neighbors d₃ (cross2D q₁ > 0) and d₄ (< 0).
    obtain ⟨⟨w₃, huw₃, hgt₃⟩, ⟨w₄, huw₄, hlt₄⟩⟩ :=
      tuttePos_exists_neighbors_both_sides h3 M hout_cyc hout_conv hq₁_ne hu_not_out
    obtain ⟨k₃, hk₃L, hk₃_eq⟩ := exists_rot_pow_lt M (d₀ := d_v) (d := ⟨(u, w₃), huw₃⟩) rfl
    obtain ⟨k₄, hk₄L, hk₄_eq⟩ := exists_rot_pow_lt M (d₀ := d_v) (d := ⟨(u, w₄), huw₄⟩) rfl
    have hk₃_ne_p : ν ((M.rot ^ k₃) d_v).snd ≠ ν u := by
      rw [hk₃_eq]; intro h; change cross2D q₁ (ν u) < cross2D q₁ (ν w₃) at hgt₃
      change ν w₃ = ν u at h; rw [h] at hgt₃; exact lt_irrefl _ hgt₃
    have hk₄_ne_p : ν ((M.rot ^ k₄) d_v).snd ≠ ν u := by
      rw [hk₄_eq]; intro h; change cross2D q₁ (ν w₄) < cross2D q₁ (ν u) at hlt₄
      change ν w₄ = ν u at h; rw [h] at hlt₄; exact lt_irrefl _ hlt₄
    have hk₃_pos : 0 < k₃ := by
      by_contra h0; have : k₃ = 0 := by omega
      subst this; exact hk₃_ne_p (by simpa [d_v] using heq.symm)
    have hk₄_pos : 0 < k₄ := by
      by_contra h0; have : k₄ = 0 := by omega
      subst this; exact hk₄_ne_p (by simpa [d_v] using heq.symm)
    have hk₃_ge : k₂ ≤ k₃ := Finset.min'_le nonP k₃
      (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk₃_pos, hk₃L⟩, hk₃_ne_p⟩)
    have hk₃_le : k₃ ≤ k₁ := Finset.le_max' nonP k₃
      (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk₃_pos, hk₃L⟩, hk₃_ne_p⟩)
    have hk₄_ge : k₂ ≤ k₄ := Finset.min'_le nonP k₄
      (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk₄_pos, hk₄L⟩, hk₄_ne_p⟩)
    have hk₄_le : k₄ ≤ k₁ := Finset.le_max' nonP k₄
      (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk₄_pos, hk₄L⟩, hk₄_ne_p⟩)
    have hq₁_zero : cross2D q₁ (ν d₁.snd) = cross2D q₁ (ν u) := by
      have : cross2D q₁ q₁ = 0 := cross2D_self q₁
      rwa [cross2D_sub_right, sub_eq_zero] at this
    have hq₂_zero : cross2D q₁ (ν d₂.snd) = cross2D q₁ (ν u) := by
      have : cross2D q₁ q₂ = 0 := by rw [hq₂_eq, cross2D_smul_right, cross2D_self, mul_zero]
      rwa [cross2D_sub_right, sub_eq_zero] at this
    have hk₃_gt_k₂ : k₂ < k₃ := lt_of_le_of_ne hk₃_ge fun hEq ↦ by
      have : ν d₂.snd = ν w₃ := by rw [show d₂ = (M.rot ^ k₂) d_v from rfl, hEq, hk₃_eq]
      rw [this] at hq₂_zero; linarith
    have hk₃_lt_k₁ : k₃ < k₁ := lt_of_le_of_ne hk₃_le fun hEq ↦ by
      have : ν d₁.snd = ν w₃ := by rw [show d₁ = (M.rot ^ k₁) d_v from rfl, ← hEq, hk₃_eq]
      rw [this] at hq₁_zero; linarith
    have hk₄_gt_k₂ : k₂ < k₄ := lt_of_le_of_ne hk₄_ge fun hEq ↦ by
      have : ν d₂.snd = ν w₄ := by rw [show d₂ = (M.rot ^ k₂) d_v from rfl, hEq, hk₄_eq]
      rw [this] at hq₂_zero; linarith
    have hk₄_lt_k₁ : k₄ < k₁ := lt_of_le_of_ne hk₄_le fun hEq ↦ by
      have : ν d₁.snd = ν w₄ := by rw [show d₁ = (M.rot ^ k₁) d_v from rfl, ← hEq, hk₄_eq]
      rw [this] at hq₁_zero; linarith
    have hk₃_ne_k₄ : k₃ ≠ k₄ := fun hEq ↦ by
      have : w₃ = w₄ := by
        have h1 : ((M.rot ^ k₃) d_v).snd = ((M.rot ^ k₄) d_v).snd := by rw [hEq]
        rwa [hk₃_eq, hk₄_eq] at h1
      subst this; linarith
    obtain ⟨tie, htie_inj⟩ := exists_injective_real (V := V)
    rcases lt_or_gt_of_ne hk₃_ne_k₄ with h34 | h43
    · -- Order k₂ < k₃ < k₄ < k₁: choose η = I * q₁ so cross2D η q₁ > 0, cross2D η q₂ < 0!
      -- Since `cross2D (I * q₁) q₁ < 0`, setting `η = -(I * q₁)` gives `cross2D η q₁ > 0`.
      -- Then d₂ (-), d₃ (+), d₄ (-), d₁ (+) → alternates (-, +, -, +)!
      let η : ℂ := -(Complex.I * q₁)
      have hindep : cross2D q₁ η ≠ 0 := by
        rw [cross2D_neg_right, neg_ne_zero]; exact ne_of_gt (cross2D_I_mul_pos hq₁_ne)
      let S : Finset ℂ := {ν w₃ - ν u, ν u - ν w₄}
      have hS : ∀ z ∈ S, 0 < cross2D q₁ z := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rw [cross2D_sub_right] <;> linarith
      obtain ⟨t, ht_pos, hξ_ne, hξ_S, hξ_out⟩ :=
        exists_pos_perturb_generic_outer hout_conv hindep S hS
      let ξ := q₁ + t • η
      obtain ⟨x, v_min, v_max, -, hvmin_out, hvmax_out, -, hx_lt, -, hsc, -, -, -⟩ :=
        exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
      have hx_d₁ : x u < x d₁.snd := by
        apply hx_lt
        have hpos : 0 < cross2D ξ q₁ := by
          dsimp only [ξ, η]
          rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_neg_left,
            cross2D_skew, neg_neg]
          exact mul_pos ht_pos (cross2D_I_mul_pos hq₁_ne)
        rw [cross2D_sub_right] at hpos; linarith
      have hx_d₂ : x d₂.snd < x u := by
        apply hx_lt
        have hneg : cross2D ξ q₂ < 0 := by
          rw [hq₂_eq, cross2D_smul_right, neg_mul]
          have hpos : 0 < cross2D ξ q₁ := by
            dsimp only [ξ, η]
            rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_neg_left,
              cross2D_skew, neg_neg]
            exact mul_pos ht_pos (cross2D_I_mul_pos hq₁_ne)
          nlinarith
        rw [cross2D_sub_right] at hneg; linarith
      have hx_w₃ : x u < x w₃ := by
        apply hx_lt
        have h := hξ_S (ν w₃ - ν u) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hx_w₄ : x w₄ < x u := by
        apply hx_lt
        have h := hξ_S (ν u - ν w₄) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      -- Shift origin to d₂ = (M.rot ^ k₂) d_v!
      have hper_eq : Function.minimalPeriod M.rot d₂ = L := by
        have hsc' : M.rot.SameCycle d_v d₂ := ⟨(k₂ : ℤ), by simp [d₂]⟩
        exact hsc'.minimalPeriod_eq.symm
      have hpow_d₂ : ∀ m : ℕ, (M.rot ^ m) d₂ = (M.rot ^ (k₂ + m)) d_v := by
        intro m; simp [d₂, ← Perm.mul_apply, ← pow_add, add_comm]
      have h4 := four_le_vertexSignChanges_of_alt4 M x d₂
        (k₁ := k₃ - k₂) (k₂ := k₄ - k₂) (k₃ := k₁ - k₂)
        (by omega) (by omega) (by omega) (by rw [hper_eq]; omega)
        (by
          rw [hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₄_gt_k₂), hk₄_eq,
            show d₂.fst = u from hpow_fst k₂]
          simp [not_lt_of_gt hx_d₂, not_lt_of_gt hx_w₄])
        (by
          rw [hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₃_gt_k₂), hk₃_eq,
            hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₂_lt_k₁),
            show ((M.rot ^ k₁) d_v).fst = u from hpow_fst k₁]
          change decide (x u < x w₃) = decide (x u < x d₁.snd)
          simp [hx_w₃, hx_d₁])
        (by
          rw [hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₃_gt_k₂), hk₃_eq,
            show d₂.fst = u from hpow_fst k₂]
          simp [not_lt_of_gt hx_d₂, hx_w₃])
      rw [show d₂.fst = u from hpow_fst k₂] at h4
      have h2 := hsc u (fun h ↦ hu_not_out (h ▸ hvmin_out)) (fun h ↦ hu_not_out (h ▸ hvmax_out))
      omega
    · -- Order k₂ < k₄ < k₃ < k₁: choose η = I * q₁ so cross2D η q₁ < 0, cross2D η q₂ > 0!
      -- Then d₂ (+), d₄ (-), d₃ (+), d₁ (-) → alternates (+, -, +, -)!
      let η : ℂ := Complex.I * q₁
      have hindep : cross2D q₁ η ≠ 0 := ne_of_gt (cross2D_I_mul_pos hq₁_ne)
      let S : Finset ℂ := {ν w₃ - ν u, ν u - ν w₄}
      have hS : ∀ z ∈ S, 0 < cross2D q₁ z := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rw [cross2D_sub_right] <;> linarith
      obtain ⟨t, ht_pos, hξ_ne, hξ_S, hξ_out⟩ :=
        exists_pos_perturb_generic_outer hout_conv hindep S hS
      let ξ := q₁ + t • η
      obtain ⟨x, v_min, v_max, -, hvmin_out, hvmax_out, -, hx_lt, -, hsc, -, -, -⟩ :=
        exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
      have hx_d₁ : x d₁.snd < x u := by
        apply hx_lt
        have hneg : cross2D ξ q₁ < 0 := by
          dsimp only [ξ, η]
          rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_skew]
          nlinarith [cross2D_I_mul_pos hq₁_ne]
        rw [cross2D_sub_right] at hneg; linarith
      have hx_d₂ : x u < x d₂.snd := by
        apply hx_lt
        have hpos : 0 < cross2D ξ q₂ := by
          rw [hq₂_eq, cross2D_smul_right, neg_mul]
          have hneg : cross2D ξ q₁ < 0 := by
            dsimp only [ξ, η]
            rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_skew]
            nlinarith [cross2D_I_mul_pos hq₁_ne]
          nlinarith
        rw [cross2D_sub_right] at hpos; linarith
      have hx_w₃ : x u < x w₃ := by
        apply hx_lt
        have h := hξ_S (ν w₃ - ν u) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hx_w₄ : x w₄ < x u := by
        apply hx_lt
        have h := hξ_S (ν u - ν w₄) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hper_eq : Function.minimalPeriod M.rot d₂ = L := by
        have hsc' : M.rot.SameCycle d_v d₂ := ⟨(k₂ : ℤ), by simp [d₂]⟩
        exact hsc'.minimalPeriod_eq.symm
      have hpow_d₂ : ∀ m : ℕ, (M.rot ^ m) d₂ = (M.rot ^ (k₂ + m)) d_v := by
        intro m; simp [d₂, ← Perm.mul_apply, ← pow_add, add_comm]
      have h4 := four_le_vertexSignChanges_of_alt4 M x d₂
        (k₁ := k₄ - k₂) (k₂ := k₃ - k₂) (k₃ := k₁ - k₂)
        (by omega) (by omega) (by omega) (by rw [hper_eq]; omega)
        (by
          rw [hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₃_gt_k₂), hk₃_eq,
            show d₂.fst = u from hpow_fst k₂]
          simp [hx_d₂, hx_w₃])
        (by
          rw [hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₄_gt_k₂), hk₄_eq,
            hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₂_lt_k₁),
            show ((M.rot ^ k₁) d_v).fst = u from hpow_fst k₁]
          change decide (x u < x w₄) = decide (x u < x d₁.snd)
          simp [not_lt_of_gt hx_w₄, not_lt_of_gt hx_d₁])
        (by
          rw [hpow_d₂, Nat.add_sub_cancel' (le_of_lt hk₄_gt_k₂), hk₄_eq,
            show d₂.fst = u from hpow_fst k₂]
          simp [hx_d₂, not_lt_of_gt hx_w₄])
      rw [show d₂.fst = u from hpow_fst k₂] at h4
      have h2 := hsc u (fun h ↦ hu_not_out (h ▸ hvmin_out)) (fun h ↦ hu_not_out (h ▸ hvmax_out))
      omega
  · -- Subcase A: q₁ and q₂ are not antipodal! Pick ξ₀ with cross2D ξ₀ q₁ > 0 and cross2D ξ₀ q₂ > 0.
    obtain ⟨ξ₀, hξ₀, hpos₁, hpos₂⟩ := exists_cross2D_pos_pair hq₁_ne hq₂_ne hanti
    let S : Finset ℂ := {q₁, q₂}
    have hS : ∀ z ∈ S, 0 < cross2D ξ₀ z := by
      intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨t, -, hξ_ne, hξ_S, hξ_out⟩ :=
      exists_pos_perturb_generic_outer hout_conv (ne_of_gt (cross2D_I_mul_pos hξ₀)) S hS
    let ξ := ξ₀ + t • (Complex.I * ξ₀)
    obtain ⟨tie, htie_inj, htie_vu⟩ := exists_injective_tie_lt huv.ne.symm
    obtain ⟨x, v_min, v_max, -, hvmin_out, hvmax_out, -, hx_lt, hx_eq, hsc, -, -, -⟩ :=
      exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
    have hx_d₁ : x u < x d₁.snd := by
      apply hx_lt
      have h := hξ_S q₁ (by simp [S]); rw [cross2D_sub_right] at h; linarith
    have hx_d₂ : x u < x d₂.snd := by
      apply hx_lt
      have h := hξ_S q₂ (by simp [S]); rw [cross2D_sub_right] at h; linarith
    have hx_v : x v < x u :=
      (hx_eq v u (by change cross2D ξ (ν v) = cross2D ξ (ν u); rw [heq])).mpr htie_vu
    obtain ⟨-, ⟨w_neg, huw_neg, hlt_neg⟩⟩ :=
      tuttePos_exists_neighbors_both_sides h3 M hout_cyc hout_conv hξ_ne hu_not_out
    obtain ⟨k_neg, hk_negL, hk_neg_eq⟩ :=
      exists_rot_pow_lt M (d₀ := d_v) (d := ⟨(u, w_neg), huw_neg⟩) rfl
    have hk_neg_ne_p : ν ((M.rot ^ k_neg) d_v).snd ≠ ν u := by
      rw [hk_neg_eq]; intro h; change cross2D ξ (ν w_neg) < cross2D ξ (ν u) at hlt_neg
      change ν w_neg = ν u at h; rw [h] at hlt_neg; exact lt_irrefl _ hlt_neg
    have hk_neg_pos : 0 < k_neg := by
      by_contra h0; have : k_neg = 0 := by omega
      subst this; exact hk_neg_ne_p (by simpa [d_v] using heq.symm)
    have hk_neg_ge : k₂ ≤ k_neg := Finset.min'_le nonP k_neg
      (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk_neg_pos, hk_negL⟩, hk_neg_ne_p⟩)
    have hk_neg_le : k_neg ≤ k₁ := Finset.le_max' nonP k_neg
      (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk_neg_pos, hk_negL⟩, hk_neg_ne_p⟩)
    have hx_w_neg : x w_neg < x u := hx_lt w_neg u hlt_neg
    have hk₂_lt_k_neg : k₂ < k_neg := lt_of_le_of_ne hk_neg_ge fun hEq ↦ by
      have : d₂.snd = w_neg := by rw [show d₂ = (M.rot ^ k₂) d_v from rfl, hEq, hk_neg_eq]
      rw [this] at hx_d₂; linarith
    have hk_neg_lt_k₁ : k_neg < k₁ := lt_of_le_of_ne hk_neg_le fun hEq ↦ by
      have : d₁.snd = w_neg := by rw [show d₁ = (M.rot ^ k₁) d_v from rfl, ← hEq, hk_neg_eq]
      rw [this] at hx_d₁; linarith
    have h4 := four_le_vertexSignChanges_of_alt4 M x d_v
      (k₁ := k₂) (k₂ := k_neg) (k₃ := k₁) hk₂_Ioo.1 hk₂_lt_k_neg hk_neg_lt_k₁ hk₁_Ioo.2
      (by rw [hk_neg_eq]; simp [d_v, not_lt_of_gt hx_v, not_lt_of_gt hx_w_neg])
      (by
        rw [show ((M.rot ^ k₂) d_v).fst = u from hpow_fst k₂,
          show ((M.rot ^ k₁) d_v).fst = u from hpow_fst k₁]
        simp [d₂, d₁, hx_d₂, hx_d₁])
      (by
        rw [show ((M.rot ^ k₂) d_v).fst = u from hpow_fst k₂]
        simp [d_v, d₂, not_lt_of_gt hx_v, hx_d₂])
    have h2 := hsc u (fun h ↦ hu_not_out (h ▸ hvmin_out)) (fun h ↦ hu_not_out (h ▸ hvmax_out))
    exact absurd (h4.trans_eq h2) (by decide)

/-- **No `180°` Corners**: at every vertex `u`, two consecutive outgoing darts `d` and `M.rot d`
never point in strictly opposite directions. -/
theorem tuttePos_no_antipodal_corner [Fintype V] {H : SimpleGraph V}
    (h3 : H.IsVertexConnected 3) (M : PlanarMap H) {outer : List V}
    (hout_cyc : H.IsCycleList outer) {ν₀ : V → ℂ} (hout_conv : IsStrictConvexPoly ν₀ outer)
    (d : H.Dart) :
    let hconn := h3.connected (by decide)
    have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
    let ν := tuttePos H hconn outer hout_ne ν₀
    ¬ ∃ lam : ℝ, 0 < lam ∧ ν (M.rot d).snd - ν d.fst = (-lam) • (ν d.snd - ν d.fst) := by
  classical
  dsimp only
  have hconn := h3.connected (by decide)
  have hout_ne : outer ≠ [] := fun h ↦ by have := hout_conv.1; simp [h] at this
  set ν := tuttePos H hconn outer hout_ne ν₀
  have hν_eq : ∀ w ∈ outer, ν w = ν₀ w := fun w hw ↦ tuttePos_eq_of_mem H hconn outer hout_ne ν₀ hw
  have hconv_ν : IsStrictConvexPoly ν outer := by
    refine ⟨hout_conv.1, hout_conv.2.1, fun i j h1 h2 ↦ ?_⟩
    rw [hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _), hν_eq _ (List.getElem_mem _)]
    exact hout_conv.2.2 i j h1 h2
  rintro ⟨lam, hlam, hanti⟩
  set u := d.fst
  set d₁ := d
  set d₂ := M.rot d
  set q₁ := ν d₁.snd - ν u
  set q₂ := ν d₂.snd - ν u
  have hq₁_ne : q₁ ≠ 0 :=
    sub_ne_zero.mpr (tuttePos_adj_ne h3 M hout_cyc hout_conv d₁.adj).symm
  have hq₂_ne : q₂ ≠ 0 :=
    sub_ne_zero.mpr (tuttePos_adj_ne h3 M hout_cyc hout_conv
      (show H.Adj d.fst (M.rot d).snd by rw [← M.rot_fst d]; exact (M.rot d).adj)).symm
  by_cases hu_out : u ∈ outer
  · obtain ⟨i, hi, hui⟩ := List.getElem_of_mem hu_out
    have hlen : 3 ≤ outer.length := hconv_ν.1
    let fi : Fin outer.length := ⟨i, hi⟩
    let i_next : Fin outer.length := ⟨(i + 1) % outer.length, Nat.mod_lt _ (by omega)⟩
    let i_prev : Fin outer.length :=
      ⟨(i + outer.length - 1) % outer.length, Nat.mod_lt _ (by omega)⟩
    have hprev_succ : (i_prev.val + 1) % outer.length = i := by
      change ((i + outer.length - 1) % outer.length + 1) % outer.length = i
      rw [Nat.mod_add_mod, show i + outer.length - 1 + 1 = i + outer.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    let e₁ := ν outer[i_next.val] - ν u
    let e₂ := ν outer[i_prev.val] - ν u
    have he₁₂ : 0 < cross2D e₁ e₂ := by
      have hne1 : i_prev ≠ fi := by
        intro h; have hv := congrArg Fin.val h
        have h1 : (i_prev.val + 1) % outer.length = (i + 1) % outer.length := by rw [hv]
        rw [hprev_succ] at h1
        by_cases hi1 : i + 1 < outer.length
        · rw [Nat.mod_eq_of_lt hi1] at h1; omega
        · have hlast : i + 1 = outer.length := by omega
          rw [hlast, Nat.mod_self] at h1; omega
      have hne2 : i_prev.val ≠ (i + 1) % outer.length := by
        intro h
        have h1 : (i_prev.val + 1) % outer.length =
            ((i + 1) % outer.length + 1) % outer.length := by
          rw [h]
        rw [hprev_succ, Nat.mod_add_mod] at h1
        by_cases hi2 : i + 2 < outer.length
        · rw [Nat.mod_eq_of_lt hi2] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hcr := hconv_ν.2.2 fi i_prev hne1 hne2
      simpa only [e₁, e₂, fi, i_next, hui] using hcr
    have hcone : ∀ w : V, ν w - ν u ≠ 0 →
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ ν w - ν u = α • e₁ + β • e₂ := by
      intro w hwne
      have hmem : ν w ∈ polyClosed ν outer := tuttePos_mem_polyClosed h3 hout_cyc hout_conv w
      have hc1 : 0 ≤ cross2D e₁ (ν w - ν u) := by
        simpa only [e₁, fi, i_next, hui] using hmem fi
      have hc2 : 0 ≤ cross2D (ν w - ν u) e₂ := by
        have hp := hmem i_prev
        have h1 : ν outer[(i_prev.val + 1) % outer.length] - ν outer[i_prev.val] = -e₂ := by
          simp [e₂, hprev_succ, hui]
        have h2 : ν w - ν outer[i_prev.val] = (ν w - ν u) - e₂ := by
          simp [e₂]
        rw [h1, h2, cross2D_sub_right, cross2D_neg_left, cross2D_neg_left, cross2D_self,
          neg_zero, sub_zero, cross2D_skew, neg_neg] at hp
        exact hp
      obtain ⟨α, β, hα, hβ, hcomb⟩ := exists_nonneg_comb_of_cross2D_nonneg he₁₂ hc1 hc2
      have hpos : 0 < α + β := by
        by_contra hle
        have hα0 : α = 0 := by linarith
        have hβ0 : β = 0 := by linarith
        rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hcomb
        exact hwne hcomb
      exact ⟨α, β, hα, hβ, hpos, hcomb⟩
    obtain ⟨α₁, β₁, hα₁, hβ₁, hpos₁, hcomb₁⟩ := hcone d₁.snd hq₁_ne
    obtain ⟨α₂, β₂, hα₂, hβ₂, hpos₂, hcomb₂⟩ := hcone d₂.snd hq₂_ne
    have h0 : (α₂ + lam * α₁) • e₁ + (β₂ + lam * β₁) • e₂ = 0 := by
      have : q₂ + lam • q₁ = 0 := by rw [hanti, neg_smul, neg_add_cancel]
      rw [show q₂ = α₂ • e₁ + β₂ • e₂ from hcomb₂,
        show q₁ = α₁ • e₁ + β₁ • e₂ from hcomb₁] at this
      calc (α₂ + lam * α₁) • e₁ + (β₂ + lam * β₁) • e₂
          = (α₂ • e₁ + β₂ • e₂) + lam • (α₁ • e₁ + β₁ • e₂) := by module
        _ = 0 := this
    have hc1 : cross2D ((α₂ + lam * α₁) • e₁ + (β₂ + lam * β₁) • e₂) e₂ = 0 := by
      rw [h0, cross2D_zero_left]
    rw [cross2D_add_left, cross2D_smul_left, cross2D_smul_left, cross2D_self, mul_zero,
      add_zero] at hc1
    have hc2 : cross2D e₁ ((α₂ + lam * α₁) • e₁ + (β₂ + lam * β₁) • e₂) = 0 := by
      rw [h0, cross2D_zero_right]
    rw [cross2D_add_right, cross2D_smul_right, cross2D_smul_right, cross2D_self, mul_zero,
      zero_add] at hc2
    have hA : α₂ + lam * α₁ = 0 := (mul_eq_zero.mp hc1).resolve_right (ne_of_gt he₁₂)
    have hB : β₂ + lam * β₁ = 0 := (mul_eq_zero.mp hc2).resolve_right (ne_of_gt he₁₂)
    nlinarith
  · -- Interior vertex u ∉ outer: exact same perturbation as Subcase B of tuttePos_adj_ne!
    let L := Function.minimalPeriod M.rot d₁
    have hL_ge : 3 ≤ L := by
      have : Finite H.Dart := M.finite_dart
      -- u has degree ≥ 3 since H is 3-connected.
      have hdeg := three_le_degree_of_isVertexConnected_three h3 u
      by_contra hlt
      push Not at hlt
      have hsub : H.neighborSet u ⊆ {d₁.snd, (M.rot d₁).snd} := by
        intro w hw
        obtain ⟨k, hkL, hk_eq⟩ := exists_rot_pow_lt M (d₀ := d₁) (d := ⟨(u, w), hw⟩) rfl
        have hk2 : k = 0 ∨ k = 1 := by omega
        rcases hk2 with rfl | rfl
        · left; simpa using (congrArg (fun e : H.Dart ↦ e.snd) hk_eq).symm
        · right; simpa using (congrArg (fun e : H.Dart ↦ e.snd) hk_eq).symm
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle2 : ({d₁.snd, (M.rot d₁).snd} : Set V).ncard ≤ 2 := by
        calc ({d₁.snd, (M.rot d₁).snd} : Set V).ncard
            ≤ ({(M.rot d₁).snd} : Set V).ncard + 1 := Set.ncard_insert_le _ _
          _ = 2 := by rw [Set.ncard_singleton]
      omega
    obtain ⟨⟨w₃, huw₃, hgt₃⟩, ⟨w₄, huw₄, hlt₄⟩⟩ :=
      tuttePos_exists_neighbors_both_sides h3 M hout_cyc hout_conv hq₁_ne hu_out
    obtain ⟨k₃, hk₃L, hk₃_eq⟩ := exists_rot_pow_lt M (d₀ := d₁) (d := ⟨(u, w₃), huw₃⟩) rfl
    obtain ⟨k₄, hk₄L, hk₄_eq⟩ := exists_rot_pow_lt M (d₀ := d₁) (d := ⟨(u, w₄), huw₄⟩) rfl
    have hq₁_zero : cross2D q₁ (ν d₁.snd) = cross2D q₁ (ν u) := by
      have : cross2D q₁ q₁ = 0 := cross2D_self q₁
      rwa [cross2D_sub_right, sub_eq_zero] at this
    have hq₂_zero : cross2D q₁ (ν d₂.snd) = cross2D q₁ (ν u) := by
      have : cross2D q₁ q₂ = 0 := by rw [hanti, cross2D_smul_right, cross2D_self, mul_zero]
      rwa [cross2D_sub_right, sub_eq_zero] at this
    have hk₃_ge2 : 2 ≤ k₃ := by
      by_contra hlt; have : k₃ = 0 ∨ k₃ = 1 := by omega
      rcases this with rfl | rfl
      · have : d₁.snd = w₃ := by simpa using congrArg (fun e : H.Dart ↦ e.snd) hk₃_eq
        rw [← this] at hgt₃; linarith
      · have : d₂.snd = w₃ := by simpa [d₂] using congrArg (fun e : H.Dart ↦ e.snd) hk₃_eq
        rw [← this] at hgt₃; linarith
    have hk₄_ge2 : 2 ≤ k₄ := by
      by_contra hlt; have : k₄ = 0 ∨ k₄ = 1 := by omega
      rcases this with rfl | rfl
      · have : d₁.snd = w₄ := by simpa using congrArg (fun e : H.Dart ↦ e.snd) hk₄_eq
        rw [← this] at hlt₄; linarith
      · have : d₂.snd = w₄ := by simpa [d₂] using congrArg (fun e : H.Dart ↦ e.snd) hk₄_eq
        rw [← this] at hlt₄; linarith
    have hk₃_ne_k₄ : k₃ ≠ k₄ := fun hEq ↦ by
      have : w₃ = w₄ := by
        have h1 : ((M.rot ^ k₃) d₁).snd = ((M.rot ^ k₄) d₁).snd := by rw [hEq]
        rwa [hk₃_eq, hk₄_eq] at h1
      subst this; linarith
    have hpow_fst : ∀ k : ℕ, ((M.rot ^ k) d₁).fst = u := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
    obtain ⟨tie, htie_inj⟩ := exists_injective_real (V := V)
    rcases lt_or_gt_of_ne hk₃_ne_k₄ with h34 | h43
    · -- Order 0 < 1 < k₃ < k₄ < L: d₁ (+), d₂ (-), d₃ (+), d₄ (-) via η = -(I * q₁)!
      let η : ℂ := -(Complex.I * q₁)
      have hindep : cross2D q₁ η ≠ 0 := by
        rw [cross2D_neg_right, neg_ne_zero]; exact ne_of_gt (cross2D_I_mul_pos hq₁_ne)
      let S : Finset ℂ := {ν w₃ - ν u, ν u - ν w₄}
      have hS : ∀ z ∈ S, 0 < cross2D q₁ z := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rw [cross2D_sub_right] <;> linarith
      obtain ⟨t, ht_pos, hξ_ne, hξ_S, hξ_out⟩ :=
        exists_pos_perturb_generic_outer hout_conv hindep S hS
      let ξ := q₁ + t • η
      obtain ⟨x, v_min, v_max, -, hvmin_out, hvmax_out, -, hx_lt, -, hsc, -, -, -⟩ :=
        exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
      have hx_d₁ : x u < x d₁.snd := by
        apply hx_lt
        have hpos : 0 < cross2D ξ q₁ := by
          dsimp only [ξ, η]
          rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_neg_left,
            cross2D_skew, neg_neg]
          exact mul_pos ht_pos (cross2D_I_mul_pos hq₁_ne)
        rw [cross2D_sub_right] at hpos; linarith
      have hx_d₂ : x d₂.snd < x u := by
        apply hx_lt
        have hneg : cross2D ξ q₂ < 0 := by
          rw [hanti, cross2D_smul_right, neg_mul]
          have hpos : 0 < cross2D ξ q₁ := by
            dsimp only [ξ, η]
            rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_neg_left,
              cross2D_skew, neg_neg]
            exact mul_pos ht_pos (cross2D_I_mul_pos hq₁_ne)
          nlinarith
        rw [cross2D_sub_right] at hneg; linarith
      have hx_w₃ : x u < x w₃ := by
        apply hx_lt
        have h := hξ_S (ν w₃ - ν u) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hx_w₄ : x w₄ < x u := by
        apply hx_lt
        have h := hξ_S (ν u - ν w₄) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have h4 := four_le_vertexSignChanges_of_alt4 M x d₁ (k₁ := 1) (k₂ := k₃) (k₃ := k₄)
        zero_lt_one (by omega) h34 hk₄L
        (by rw [hk₃_eq]; simp [d₁, u, hx_d₁, hx_w₃])
        (by rw [pow_one, hk₄_eq, show M.rot d₁ = d₂ from rfl, show d₂.fst = u from M.rot_fst d]
            simp [not_lt_of_gt hx_d₂, not_lt_of_gt hx_w₄])
        (by rw [pow_one, show M.rot d₁ = d₂ from rfl, show d₂.fst = u from M.rot_fst d]
            simp [d₁, u, hx_d₁, not_lt_of_gt hx_d₂])
      have h2 := hsc u (fun h ↦ hu_out (h ▸ hvmin_out)) (fun h ↦ hu_out (h ▸ hvmax_out))
      exact absurd (h4.trans_eq h2) (by decide)
    · -- Order 0 < 1 < k₄ < k₃ < L: d₁ (-), d₂ (+), d₄ (-), d₃ (+) via η = I * q₁!
      let η : ℂ := Complex.I * q₁
      have hindep : cross2D q₁ η ≠ 0 := ne_of_gt (cross2D_I_mul_pos hq₁_ne)
      let S : Finset ℂ := {ν w₃ - ν u, ν u - ν w₄}
      have hS : ∀ z ∈ S, 0 < cross2D q₁ z := by
        intro z hz; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rw [cross2D_sub_right] <;> linarith
      obtain ⟨t, ht_pos, hξ_ne, hξ_S, hξ_out⟩ :=
        exists_pos_perturb_generic_outer hout_conv hindep S hS
      let ξ := q₁ + t • η
      obtain ⟨x, v_min, v_max, -, hvmin_out, hvmax_out, -, hx_lt, -, hsc, -, -, -⟩ :=
        exists_perturbed_height h3 M hout_cyc hout_conv hξ_ne hξ_out htie_inj
      have hx_d₁ : x d₁.snd < x u := by
        apply hx_lt
        have hneg : cross2D ξ q₁ < 0 := by
          dsimp only [ξ, η]
          rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_skew]
          nlinarith [cross2D_I_mul_pos hq₁_ne]
        rw [cross2D_sub_right] at hneg; linarith
      have hx_d₂ : x u < x d₂.snd := by
        apply hx_lt
        have hpos : 0 < cross2D ξ q₂ := by
          rw [hanti, cross2D_smul_right, neg_mul]
          have hneg : cross2D ξ q₁ < 0 := by
            dsimp only [ξ, η]
            rw [cross2D_add_left, cross2D_self, zero_add, cross2D_smul_left, cross2D_skew]
            nlinarith [cross2D_I_mul_pos hq₁_ne]
          nlinarith
        rw [cross2D_sub_right] at hpos; linarith
      have hx_w₃ : x u < x w₃ := by
        apply hx_lt
        have h := hξ_S (ν w₃ - ν u) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have hx_w₄ : x w₄ < x u := by
        apply hx_lt
        have h := hξ_S (ν u - ν w₄) (by simp [S])
        rw [cross2D_sub_right] at h; linarith
      have h4 := four_le_vertexSignChanges_of_alt4 M x d₁ (k₁ := 1) (k₂ := k₄) (k₃ := k₃)
        zero_lt_one (by omega) h43 hk₃L
        (by rw [hk₄_eq]; simp [d₁, u, not_lt_of_gt hx_d₁, not_lt_of_gt hx_w₄])
        (by rw [pow_one, hk₃_eq, show M.rot d₁ = d₂ from rfl, show d₂.fst = u from M.rot_fst d]
            simp [hx_d₂, hx_w₃])
        (by rw [pow_one, show M.rot d₁ = d₂ from rfl, show d₂.fst = u from M.rot_fst d]
            simp [d₁, u, not_lt_of_gt hx_d₁, hx_d₂])
      have h2 := hsc u (fun h ↦ hu_out (h ▸ hvmin_out)) (fun h ↦ hu_out (h ▸ hvmax_out))
      exact absurd (h4.trans_eq h2) (by decide)


end TutteNoDegeneracy

end Papers.arxiv_2410_12083
