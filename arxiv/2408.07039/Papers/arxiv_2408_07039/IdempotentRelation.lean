module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abbadini, Dirk Hofmann,
   "Barr-coexactness for metric compact Hausdorff spaces", arXiv:2408.07039,
   https://arxiv.org/abs/2408.07039, DOI: https://doi.org/10.70930/tac/9suljz7r. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07039.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Idempotent Lower Semicontinuous Relations on Compact Hausdorff Spaces

This module formalizes Lemma 5.13 (`l:idempotents-are-reflexive-up-to-iso`) and Remark 5.14
(`r:enough-reflexive`) of Abbadini–Hofmann (*Barr-coexactness for metric compact Hausdorff spaces*,
arXiv:2408.07039) under standard Lean axioms:

* `exists_zero_diag_add_eq_of_idempotent`: if `ρ : X → X → ℝ≥0∞` is idempotent and continuous
  into the upper topology on a compact Hausdorff space `X`, then for all `x, y ∈ X` with
  `ρ x y ≠ ⊤` there exists `a ∈ X` with `ρ a a = 0` and `ρ x y = ρ x a + ρ a y`.
* `idempotent_continuous_eq_iInf_zero_diag`: under the same hypotheses,
  `ρ x y = ⨅ a : {a : X // ρ a a = 0}, (ρ x a.1 + ρ a.1 y)` for all `x, y ∈ X`.
* `exists_refl_between_of_isClosed_idempotent_rel`: for any closed idempotent binary relation `r`
  on a compact Hausdorff space `X`, whenever `r x y` holds there exists `a ∈ X` such that
  `r x a`, `r a a`, and `r a y`.
-/

public section

namespace Papers.arxiv_2408_07039

open Topology Set Filter
open scoped ENNReal BigOperators

/-! ### Private auxiliary lemmas for chains, averages, and closed covers -/

/-- A finite cover of a topological space by closed subsets. -/
private structure ClosedCover (X : Type*) [TopologicalSpace X] where
  /-- The finite collection of closed sets. -/
  sets : Finset (Set X)
  /-- Every member of the cover is closed. -/
  isClosed : ∀ K ∈ sets, IsClosed K
  /-- The union of the cover is the whole space. -/
  cover : ⋃ K ∈ sets, K = Set.univ

private theorem exists_chain_sum_eq {X : Type*} (ρ : X → X → ℝ≥0∞)
    (hstep : ∀ u v : X, ∃ z : X, ρ u v = ρ u z + ρ z v) (x y : X) :
    ∀ l : ℕ, ∃ c : ℕ → X,
      c 0 = x ∧ c (l + 1) = y ∧ ∑ i ∈ Finset.range (l + 1), ρ (c i) (c (i + 1)) = ρ x y := by
  intro l
  induction l with
  | zero =>
    refine ⟨fun n => if n = 0 then x else y, by simp, by simp, ?_⟩
    simp
  | succ l ih =>
    obtain ⟨c, hc0, hcl, hsum⟩ := ih
    obtain ⟨z, hz⟩ := hstep (c l) y
    let c' : ℕ → X := fun n => if n ≤ l then c n else if n = l + 1 then z else y
    have hc'0 : c' 0 = x := by
      simp [c', hc0]
    have hc'last : c' (l + 2) = y := by
      simp [c']
    have hsum' : ∑ i ∈ Finset.range (l + 2), ρ (c' i) (c' (i + 1)) = ρ x y := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hcongr : ∑ i ∈ Finset.range l, ρ (c' i) (c' (i + 1)) =
          ∑ i ∈ Finset.range l, ρ (c i) (c (i + 1)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hil : i < l := Finset.mem_range.mp hi
        have h1 : c' i = c i := by
          simp [c', le_of_lt hil]
        have h2 : c' (i + 1) = c (i + 1) := by
          simp [c', Nat.succ_le_of_lt hil]
        rw [h1, h2]
      have hl1 : c' l = c l := by simp [c']
      have hl2 : c' (l + 1) = z := by simp [c']
      have hlast : ρ (c l) z + ρ z y = ρ (c l) (c (l + 1)) := by
        rw [← hz, hcl]
      rw [hcongr, hl1, hl2, hc'last, add_assoc, hlast, ← Finset.sum_range_succ]
      exact hsum
    exact ⟨c', hc'0, hc'last, hsum'⟩

private theorem chain_dist_le_sum_Ico {X : Type*} {ρ : X → X → ℝ≥0∞}
    (htri : ∀ u v w : X, ρ u w ≤ ρ u v + ρ v w) (c : ℕ → X) {a b : ℕ} (hab : a < b) :
    ρ (c a) (c b) ≤ ∑ i ∈ Finset.Ico a b, ρ (c i) (c (i + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (le_of_lt hk)]
    exact le_trans (htri (c a) (c k) (c (k + 1))) (add_le_add ih le_rfl)

private theorem sum_Ico_telescope {f : ℕ → ℝ≥0∞} {g : ℕ → ℕ} {n : ℕ}
    (hg : ∀ j, j + 1 < n → g j ≤ g (j + 1)) :
    ∀ k < n, ∑ j ∈ Finset.range k, ∑ t ∈ Finset.Ico (g j) (g (j + 1)), f t =
      ∑ t ∈ Finset.Ico (g 0) (g k), f t := by
  have h0_le : ∀ m < n, g 0 ≤ g m := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ihm =>
      intro hm
      exact le_trans (ihm (Nat.lt_of_succ_lt hm)) (hg m hm)
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    rw [Finset.sum_range_succ, ih hk_lt, Finset.sum_Ico_consecutive f (h0_le k hk_lt) (hg k hk)]

private theorem card_mul_lt_sum_of_lt {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ≥0∞} {lam : ℝ≥0∞} (h : ∀ i ∈ s, lam < f i) :
    (s.card : ℝ≥0∞) * lam < ∑ i ∈ s, f i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using h a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha : lam < f a := h a (Finset.mem_cons_self a t)
    have ht_lt : (t.card : ℝ≥0∞) * lam < ∑ i ∈ t, f i :=
      ih fun i hi => h i (Finset.mem_cons_of_mem hi)
    rw [Finset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_cons, add_comm]
    exact ENNReal.add_lt_add ha ht_lt

private theorem exists_le_of_sum_le_card_mul {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ≥0∞} {lam : ℝ≥0∞} (hsum : ∑ i ∈ s, f i ≤ (s.card : ℝ≥0∞) * lam) :
    ∃ i ∈ s, f i ≤ lam := by
  by_contra h
  push Not at h
  exact not_lt_of_ge hsum (card_mul_lt_sum_of_lt hs h)

private theorem exists_nat_ge_two_and_le_mul {r lam : ℝ≥0∞} (hr : r ≠ ⊤) (hlam : 0 < lam) :
    ∃ m : ℕ, 2 ≤ m ∧ r ≤ ((m - 1 : ℕ) : ℝ≥0∞) * lam := by
  by_cases htop : lam = ⊤
  · refine ⟨2, le_rfl, ?_⟩
    simp [htop]
  · have hlam_nn_pos : (0 : NNReal) < lam.toNNReal :=
      ENNReal.toNNReal_pos (ne_of_gt hlam) htop
    obtain ⟨k, hk⟩ := exists_nat_gt (r.toNNReal / lam.toNNReal)
    refine ⟨max 2 (k + 1), le_max_left _ _, ?_⟩
    have hkm : k ≤ max 2 (k + 1) - 1 := by omega
    have hr_le : r ≤ (k : ℝ≥0∞) * lam := by
      have h1 : r.toNNReal ≤ (k : NNReal) * lam.toNNReal :=
        (div_le_iff₀ hlam_nn_pos).mp (le_of_lt hk)
      calc r = (r.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hr).symm
        _ ≤ (((k : NNReal) * lam.toNNReal : NNReal) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
        _ = (k : ℝ≥0∞) * (lam.toNNReal : ℝ≥0∞) := by simp
        _ = (k : ℝ≥0∞) * lam := by rw [ENNReal.coe_toNNReal htop]
    exact le_trans hr_le (mul_le_mul_left (Nat.cast_le.mpr hkm) lam)

/-! ### Main results -/

/-- If `ρ : X → X → ℝ≥0∞` on a compact Hausdorff space `X` is continuous with respect to the
upper topology on `[0, ∞]` and idempotent (`ρ x y = ⨅ z, (ρ x z + ρ z y)`), then for every
`x, y ∈ X` with `ρ x y ≠ ⊤` there exists a point `a ∈ X` with `ρ a a = 0` and
`ρ x y = ρ x a + ρ a y`. -/
theorem exists_zero_diag_add_eq_of_idempotent
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ρ : X → X → ℝ≥0∞)
    (hρ_cont : Continuous (fun p : X × X => Topology.WithUpper.toUpper (ρ p.1 p.2)))
    (hρ_idem : ∀ x y : X, ρ x y = ⨅ z : X, (ρ x z + ρ z y)) :
    ∀ x y : X, ρ x y ≠ ⊤ → ∃ a : X, ρ a a = 0 ∧ ρ x y = ρ x a + ρ a y := by
  classical
  intro x y hxy
  have : Nonempty X := ⟨x⟩
  have htri : ∀ u v w : X, ρ u w ≤ ρ u v + ρ v w := fun u v w =>
    (hρ_idem u w).le.trans (iInf_le (fun z => ρ u z + ρ z w) v)
  have hρ_lsc : LowerSemicontinuous (fun p : X × X => ρ p.1 p.2) :=
    continuous_toUpper_iff_lowerSemicontinuous.mp hρ_cont
  have hstep : ∀ u v : X, ∃ z : X, ρ u v = ρ u z + ρ z v := by
    intro u v
    have hlsc1 : LowerSemicontinuous (fun z : X => ρ u z) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hρ_lsc t).preimage
        (Continuous.prodMk_right u)
    have hlsc2 : LowerSemicontinuous (fun z : X => ρ z v) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hρ_lsc t).preimage
        (Continuous.prodMk_left v)
    obtain ⟨z, hz⟩ := exists_eq_iInf_of_lowerSemicontinuous
      (lowerSemicontinuous_add_ennreal hlsc1 hlsc2)
    exact ⟨z, (hρ_idem u v).trans hz.symm⟩
  -- Define the codirected family `D (𝒜, λ)` of closed nonempty sets.
  let W : ℝ≥0∞ → Set X → Prop := fun lam K =>
    ∃ u ∈ K, ∃ v ∈ K, ρ u v ≤ lam ∧ ρ x u + ρ u v + ρ v y = ρ x y
  let Idx := ClosedCover X × {lam : ℝ≥0∞ // 0 < lam}
  let D : Idx → Set X := fun p => ⋃ K ∈ p.1.sets, ⋃ (_ : W p.2.1 K), K
  have hmem_D : ∀ p z, z ∈ D p ↔ ∃ K ∈ p.1.sets, W p.2.1 K ∧ z ∈ K := by
    intro p z
    simp only [D, Set.mem_iUnion, exists_prop]
  have hIdx_ne : Nonempty Idx :=
    ⟨⟨⟨{Set.univ}, fun K hK => by rw [Finset.mem_singleton.mp hK]; exact isClosed_univ, by simp⟩,
      ⟨⊤, ENNReal.zero_lt_top⟩⟩⟩
  have hD_closed : ∀ p : Idx, IsClosed (D p) := by
    intro p
    refine Set.Finite.isClosed_biUnion p.1.sets.finite_toSet fun K hK => ?_
    by_cases hW : W p.2.1 K
    · simpa [hW] using p.1.isClosed K hK
    · simp [hW]
  have hD_dir : Directed (· ⊇ ·) D := by
    intro p₁ p₂
    let 𝒜 : ClosedCover X :=
      { sets := (p₁.1.sets ×ˢ p₂.1.sets).image fun q => q.1 ∩ q.2
        isClosed := by
          intro K hK
          rcases Finset.mem_image.mp hK with ⟨⟨K₁, K₂⟩, hq, rfl⟩
          rcases Finset.mem_product.mp hq with ⟨hK₁, hK₂⟩
          exact (p₁.1.isClosed K₁ hK₁).inter (p₂.1.isClosed K₂ hK₂)
        cover := by
          ext z
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
          have hz₁ : z ∈ ⋃ K ∈ p₁.1.sets, K := by rw [p₁.1.cover]; trivial
          have hz₂ : z ∈ ⋃ K ∈ p₂.1.sets, K := by rw [p₂.1.cover]; trivial
          rcases Set.mem_iUnion₂.mp hz₁ with ⟨K₁, hK₁, hzK₁⟩
          rcases Set.mem_iUnion₂.mp hz₂ with ⟨K₂, hK₂, hzK₂⟩
          refine ⟨K₁ ∩ K₂, Finset.mem_image.mpr ⟨(K₁, K₂), Finset.mem_product.mpr ⟨hK₁, hK₂⟩, rfl⟩,
            hzK₁, hzK₂⟩ }
    let lam : {lam : ℝ≥0∞ // 0 < lam} := ⟨min p₁.2.1 p₂.2.1, lt_min p₁.2.2 p₂.2.2⟩
    refine ⟨(𝒜, lam), ?_, ?_⟩
    · intro z hz
      rcases (hmem_D (𝒜, lam) z).mp hz with ⟨K, hK, ⟨u, hu, v, hv, huv, heq⟩, hzK⟩
      rcases Finset.mem_image.mp hK with ⟨⟨K₁, K₂⟩, hq, rfl⟩
      rcases Finset.mem_product.mp hq with ⟨hK₁, _⟩
      exact (hmem_D p₁ z).mpr ⟨K₁, hK₁, ⟨u, hu.1, v, hv.1, le_trans huv (min_le_left _ _), heq⟩,
        hzK.1⟩
    · intro z hz
      rcases (hmem_D (𝒜, lam) z).mp hz with ⟨K, hK, ⟨u, hu, v, hv, huv, heq⟩, hzK⟩
      rcases Finset.mem_image.mp hK with ⟨⟨K₁, K₂⟩, hq, rfl⟩
      rcases Finset.mem_product.mp hq with ⟨_, hK₂⟩
      exact (hmem_D p₂ z).mpr ⟨K₂, hK₂, ⟨u, hu.2, v, hv.2, le_trans huv (min_le_right _ _), heq⟩,
        hzK.2⟩
  have hD_nonempty : ∀ p : Idx, (D p).Nonempty := by
    intro ⟨𝒜, lam⟩
    have h𝒜_ne : 𝒜.sets.Nonempty := by
      have hx : x ∈ ⋃ K ∈ 𝒜.sets, K := by rw [𝒜.cover]; trivial
      rcases Set.mem_iUnion₂.mp hx with ⟨K, hK, _⟩
      exact ⟨K, hK⟩
    obtain ⟨m, hm2, hrm⟩ := exists_nat_ge_two_and_le_mul hxy lam.2
    let l : ℕ := 𝒜.sets.card * m
    obtain ⟨c, hc0, hcl, hcsum⟩ := exists_chain_sum_eq ρ hstep x y l
    let I : Finset ℕ := Finset.Ico 1 (l + 1)
    have hI_card : I.card = l := by simp [I]
    have hcover_sum : l ≤ ∑ K ∈ 𝒜.sets, (I.filter fun i => c i ∈ K).card := by
      have h1 : ∀ i ∈ I, 1 ≤ ∑ K ∈ 𝒜.sets, if c i ∈ K then 1 else 0 := by
        intro i _
        have hci : c i ∈ ⋃ K ∈ 𝒜.sets, K := by rw [𝒜.cover]; trivial
        rcases Set.mem_iUnion₂.mp hci with ⟨K, hK, hciK⟩
        have hle := Finset.single_le_sum (f := fun K => if c i ∈ K then 1 else 0)
          (fun _ _ => Nat.zero_le _) hK
        simpa [hciK] using hle
      calc l = ∑ _i ∈ I, 1 := by simp [hI_card]
        _ ≤ ∑ i ∈ I, ∑ K ∈ 𝒜.sets, if c i ∈ K then 1 else 0 := Finset.sum_le_sum h1
        _ = ∑ K ∈ 𝒜.sets, ∑ i ∈ I, if c i ∈ K then 1 else 0 := Finset.sum_comm
        _ = ∑ K ∈ 𝒜.sets, (I.filter fun i => c i ∈ K).card := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.card_filter]
    have hex_K : ∃ K ∈ 𝒜.sets, m ≤ (I.filter fun i => c i ∈ K).card := by
      by_contra hlt
      push Not at hlt
      have hsum_lt : ∑ K ∈ 𝒜.sets, (I.filter fun i => c i ∈ K).card < ∑ _K ∈ 𝒜.sets, m :=
        Finset.sum_lt_sum_of_nonempty h𝒜_ne hlt
      simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
      exact not_lt_of_ge hcover_sum hsum_lt
    obtain ⟨K, hK, hmS⟩ := hex_K
    let S : Finset ℕ := I.filter fun i => c i ∈ K
    let n : ℕ := S.card
    have hn_ge_m : m ≤ n := hmS
    have hn2 : 2 ≤ n := le_trans hm2 hn_ge_m
    let emb : Fin n ↪o ℕ := S.orderEmbOfFin rfl
    let g : ℕ → ℕ := fun k => if hk : k < n then emb ⟨k, hk⟩ else 0
    have hg_mem : ∀ k, k < n → g k ∈ S := fun k hk => by
      simp only [g, hk, ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem S rfl ⟨k, hk⟩
    have hg_strict : ∀ j, j + 1 < n → g j < g (j + 1) := fun j hj => by
      have hj' : j < n := Nat.lt_of_succ_lt hj
      simp only [g, hj', hj, ↓reduceDIte]
      exact emb.strictMono (show (⟨j, hj'⟩ : Fin n) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
    have hsum_sub : ∑ j ∈ Finset.range (n - 1), ρ (c (g j)) (c (g (j + 1))) ≤
        ((n - 1 : ℕ) : ℝ≥0∞) * lam.1 := by
      have h1 : ∑ j ∈ Finset.range (n - 1), ρ (c (g j)) (c (g (j + 1))) ≤
          ∑ j ∈ Finset.range (n - 1),
            ∑ t ∈ Finset.Ico (g j) (g (j + 1)), ρ (c t) (c (t + 1)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjn : j + 1 < n := by
          have := Finset.mem_range.mp hj
          omega
        exact chain_dist_le_sum_Ico htri c (hg_strict j hjn)
      have h2 : ∑ j ∈ Finset.range (n - 1),
            ∑ t ∈ Finset.Ico (g j) (g (j + 1)), ρ (c t) (c (t + 1)) =
          ∑ t ∈ Finset.Ico (g 0) (g (n - 1)), ρ (c t) (c (t + 1)) :=
        sum_Ico_telescope (fun j hj => le_of_lt (hg_strict j hj)) (n - 1) (by omega)
      have hsub_range : Finset.Ico (g 0) (g (n - 1)) ⊆ Finset.range (l + 1) := by
        intro t ht
        have hlast : g (n - 1) ∈ S := hg_mem (n - 1) (by omega)
        have hlast_lt : g (n - 1) < l + 1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hlast).1).2
        exact Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp ht).2 hlast_lt)
      have h3 : ∑ t ∈ Finset.Ico (g 0) (g (n - 1)), ρ (c t) (c (t + 1)) ≤ ρ x y := by
        rw [← hcsum]
        exact Finset.sum_le_sum_of_subset hsub_range
      have h4 : ρ x y ≤ ((n - 1 : ℕ) : ℝ≥0∞) * lam.1 :=
        le_trans hrm (mul_le_mul_left (Nat.cast_le.mpr (Nat.sub_le_sub_right hn_ge_m 1)) lam.1)
      exact le_trans h1 (le_trans (le_of_eq h2) (le_trans h3 h4))
    have hrange_ne : (Finset.range (n - 1)).Nonempty :=
      Finset.nonempty_range_iff.mpr (by omega)
    have hsum_card : ∑ j ∈ Finset.range (n - 1), ρ (c (g j)) (c (g (j + 1))) ≤
        ((Finset.range (n - 1)).card : ℝ≥0∞) * lam.1 := by
      simpa only [Finset.card_range] using hsum_sub
    obtain ⟨j, hj_mem, hj_le⟩ := exists_le_of_sum_le_card_mul hrange_ne hsum_card
    have hjn : j + 1 < n := by
      have := Finset.mem_range.mp hj_mem
      omega
    have hj_lt : j < n := Nat.lt_of_succ_lt hjn
    have hgj_mem : g j ∈ S := hg_mem j hj_lt
    have hgj1_mem : g (j + 1) ∈ S := hg_mem (j + 1) hjn
    have huK : c (g j) ∈ K := (Finset.mem_filter.mp hgj_mem).2
    have hvK : c (g (j + 1)) ∈ K := (Finset.mem_filter.mp hgj1_mem).2
    have h0_lt : 0 < g j := by
      have h1_le : 1 ≤ g j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hgj_mem).1).1
      omega
    have hgj_lt : g j < g (j + 1) := hg_strict j hjn
    have hgj1_lt : g (j + 1) < l + 1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hgj1_mem).1).2
    have heq_sum : ρ x (c (g j)) + ρ (c (g j)) (c (g (j + 1))) + ρ (c (g (j + 1))) y = ρ x y := by
      refine le_antisymm ?_ ?_
      · have hA : ρ x (c (g j)) ≤ ∑ t ∈ Finset.Ico 0 (g j), ρ (c t) (c (t + 1)) := by
          rw [← hc0]
          exact chain_dist_le_sum_Ico htri c h0_lt
        have hB : ρ (c (g j)) (c (g (j + 1))) ≤
            ∑ t ∈ Finset.Ico (g j) (g (j + 1)), ρ (c t) (c (t + 1)) :=
          chain_dist_le_sum_Ico htri c hgj_lt
        have hC : ρ (c (g (j + 1))) y ≤
            ∑ t ∈ Finset.Ico (g (j + 1)) (l + 1), ρ (c t) (c (t + 1)) := by
          rw [← hcl]
          exact chain_dist_le_sum_Ico htri c hgj1_lt
        have hABC : ρ x (c (g j)) + ρ (c (g j)) (c (g (j + 1))) + ρ (c (g (j + 1))) y ≤
            (∑ t ∈ Finset.Ico 0 (g j), ρ (c t) (c (t + 1))) +
            (∑ t ∈ Finset.Ico (g j) (g (j + 1)), ρ (c t) (c (t + 1))) +
            (∑ t ∈ Finset.Ico (g (j + 1)) (l + 1), ρ (c t) (c (t + 1))) :=
          add_le_add (add_le_add hA hB) hC
        have hmerge1 :
            (∑ t ∈ Finset.Ico 0 (g j), ρ (c t) (c (t + 1))) +
            (∑ t ∈ Finset.Ico (g j) (g (j + 1)), ρ (c t) (c (t + 1))) =
            ∑ t ∈ Finset.Ico 0 (g (j + 1)), ρ (c t) (c (t + 1)) :=
          Finset.sum_Ico_consecutive _ (Nat.zero_le _) (le_of_lt hgj_lt)
        have hmerge2 :
            (∑ t ∈ Finset.Ico 0 (g (j + 1)), ρ (c t) (c (t + 1))) +
            (∑ t ∈ Finset.Ico (g (j + 1)) (l + 1), ρ (c t) (c (t + 1))) =
            ∑ t ∈ Finset.Ico 0 (l + 1), ρ (c t) (c (t + 1)) :=
          Finset.sum_Ico_consecutive _ (Nat.zero_le _) (le_of_lt hgj1_lt)
        rw [hmerge1, hmerge2, Nat.Ico_zero_eq_range, hcsum] at hABC
        exact hABC
      · calc ρ x y ≤ ρ x (c (g j)) + ρ (c (g j)) y := htri x (c (g j)) y
          _ ≤ ρ x (c (g j)) + (ρ (c (g j)) (c (g (j + 1))) + ρ (c (g (j + 1))) y) :=
            add_le_add le_rfl (htri (c (g j)) (c (g (j + 1))) y)
          _ = ρ x (c (g j)) + ρ (c (g j)) (c (g (j + 1))) + ρ (c (g (j + 1))) y :=
            (add_assoc _ _ _).symm
    exact ⟨c (g j), (hmem_D (𝒜, lam) (c (g j))).mpr
      ⟨K, hK, ⟨c (g j), huK, c (g (j + 1)), hvK, hj_le, heq_sum⟩, huK⟩⟩
  -- Apply compactness to obtain a point `z` in the intersection of all `D p`.
  obtain ⟨z, hz_inter⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D hD_dir hD_nonempty
      (fun p => (hD_closed p).isCompact) hD_closed
  -- Helper: any open neighborhood `U` of `z` and any `lam > 0` contain `u, v ∈ U` witnessing `W`.
  have hnbhd : ∀ (U : Set X), IsOpen U → z ∈ U → ∀ (lam : ℝ≥0∞), 0 < lam →
      ∃ u ∈ U, ∃ v ∈ U, ρ u v ≤ lam ∧ ρ x u + ρ u v + ρ v y = ρ x y := by
    intro U hU hzU lam hlam
    have hdisj : Disjoint ({z} : Set X) Uᶜ :=
      Set.disjoint_singleton_left.mpr (not_not.mpr hzU)
    obtain ⟨V₁, V₂, hV₁, hV₂, hzV₁, hUcV₂, hVdisj⟩ :=
      normal_separation isClosed_singleton hU.isClosed_compl hdisj
    have hK_sub : V₂ᶜ ⊆ U := fun w hw => by
      by_contra hwU
      exact hw (hUcV₂ hwU)
    have hzV₁_mem : z ∈ V₁ := hzV₁ (Set.mem_singleton z)
    let 𝒜 : ClosedCover X :=
      { sets := {V₂ᶜ, V₁ᶜ}
        isClosed := by
          intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hK'
          · exact hV₂.isClosed_compl
          · rw [Finset.mem_singleton.mp hK']
            exact hV₁.isClosed_compl
        cover := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, Set.mem_univ,
            iff_true, exists_prop]
          by_cases hw : w ∈ V₁
          · exact ⟨V₂ᶜ, Or.inl rfl, Set.disjoint_left.mp hVdisj hw⟩
          · exact ⟨V₁ᶜ, Or.inr rfl, hw⟩ }
    have hzD : z ∈ D (𝒜, ⟨lam, hlam⟩) := Set.mem_iInter.mp hz_inter (𝒜, ⟨lam, hlam⟩)
    rcases (hmem_D (𝒜, ⟨lam, hlam⟩) z).mp hzD with ⟨K, hK, ⟨u, huK, v, hvK, huv, heq⟩, hzK⟩
    rcases Finset.mem_insert.mp hK with rfl | hK'
    · exact ⟨u, hK_sub huK, v, hK_sub hvK, huv, heq⟩
    · rw [Finset.mem_singleton.mp hK'] at hzK
      exact absurd hzV₁_mem hzK
  -- First show `ρ x y = ρ x z + ρ z y`.
  have hz_add : ρ x y = ρ x z + ρ z y := by
    refine le_antisymm (htri x z y) ?_
    by_contra hlt
    push Not at hlt
    have hf1 : LowerSemicontinuous (fun p : X × X => ρ x p.1) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hρ_lsc t).preimage
        (continuous_const.prodMk continuous_fst)
    have hf2 : LowerSemicontinuous (fun p : X × X => ρ p.2 y) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      exact (lowerSemicontinuous_iff_isOpen_preimage.mp hρ_lsc t).preimage
        (continuous_snd.prodMk continuous_const)
    have hopen : IsOpen {p : X × X | ρ x y < ρ x p.1 + ρ p.2 y} :=
      lowerSemicontinuous_iff_isOpen_preimage.mp (lowerSemicontinuous_add_ennreal hf1 hf2) (ρ x y)
    obtain ⟨U₁, U₂, hU₁, hU₂, hzU₁, hzU₂, hUsub⟩ :=
      isOpen_prod_iff.mp hopen z z hlt
    obtain ⟨u, hu, v, hv, _, heq⟩ :=
      hnbhd (U₁ ∩ U₂) (hU₁.inter hU₂) ⟨hzU₁, hzU₂⟩ ⊤ ENNReal.zero_lt_top
    have hlt_uv : ρ x y < ρ x u + ρ v y := hUsub (Set.mk_mem_prod hu.1 hv.2)
    have hle_uv : ρ x u + ρ v y ≤ ρ x u + ρ u v + ρ v y := by
      calc ρ x u + ρ v y = ρ x u + 0 + ρ v y := by simp
        _ ≤ ρ x u + ρ u v + ρ v y := add_le_add (add_le_add le_rfl bot_le) le_rfl
    exact (ne_of_lt (lt_of_lt_of_le hlt_uv hle_uv)) heq.symm
  -- Next show `ρ z z = 0`.
  have hz_diag : ρ z z = 0 := by
    by_contra hne
    have hpos : 0 < ρ z z := pos_iff_ne_zero.mpr hne
    obtain ⟨lam, hlam_pos, hlam_lt⟩ := exists_between hpos
    have hopen : IsOpen {p : X × X | lam < ρ p.1 p.2} :=
      lowerSemicontinuous_iff_isOpen_preimage.mp hρ_lsc lam
    obtain ⟨U₁, U₂, hU₁, hU₂, hzU₁, hzU₂, hUsub⟩ :=
      isOpen_prod_iff.mp hopen z z hlam_lt
    obtain ⟨u, hu, v, hv, huv, _⟩ :=
      hnbhd (U₁ ∩ U₂) (hU₁.inter hU₂) ⟨hzU₁, hzU₂⟩ lam hlam_pos
    exact not_lt_of_ge huv (hUsub (Set.mk_mem_prod hu.1 hv.2))
  exact ⟨z, hz_diag, hz_add⟩

/-- An idempotent function `ρ : X → X → ℝ≥0∞` on a compact Hausdorff space `X` that is continuous
with respect to the upper topology on `[0, ∞]` factors through the subspace `{a : X // ρ a a = 0}`
of reflexive points: `ρ x y = ⨅ a : {a : X // ρ a a = 0}, (ρ x a.1 + ρ a.1 y)`. -/
theorem idempotent_continuous_eq_iInf_zero_diag
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ρ : X → X → ℝ≥0∞)
    (hρ_cont : Continuous (fun p : X × X => Topology.WithUpper.toUpper (ρ p.1 p.2)))
    (hρ_idem : ∀ x y : X, ρ x y = ⨅ z : X, (ρ x z + ρ z y)) :
    ∀ x y : X, ρ x y = ⨅ a : {a : X // ρ a a = 0}, (ρ x a.1 + ρ a.1 y) := by
  intro x y
  refine le_antisymm ?_ ?_
  · refine le_iInf fun a => ?_
    exact (hρ_idem x y).le.trans (iInf_le (fun z => ρ x z + ρ z y) a.1)
  · by_cases hxy : ρ x y = ⊤
    · rw [hxy]
      exact le_top
    · obtain ⟨a, ha, hadd⟩ := exists_zero_diag_add_eq_of_idempotent ρ hρ_cont hρ_idem x y hxy
      rw [hadd]
      exact iInf_le (fun b : {a : X // ρ a a = 0} => ρ x b.1 + ρ b.1 y) ⟨a, ha⟩

/-- Given a closed idempotent binary relation `r` on a compact Hausdorff space `X`, for every
`x, y ∈ X` with `r x y` there exists `a ∈ X` such that `r x a`, `r a a`, and `r a y`. -/
theorem exists_refl_between_of_isClosed_idempotent_rel
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : X → X → Prop)
    (hr_closed : IsClosed {p : X × X | r p.1 p.2})
    (hr_idem : ∀ x y : X, r x y ↔ ∃ z : X, r x z ∧ r z y) :
    ∀ x y : X, r x y → ∃ a : X, r x a ∧ r a a ∧ r a y := by
  classical
  let ρ : X → X → ℝ≥0∞ := fun x y => if r x y then 0 else ⊤
  have hρ_cont : Continuous (fun p : X × X => WithUpper.toUpper (ρ p.1 p.2)) := by
    rw [continuous_toUpper_iff_isClosed_sublevel]
    intro u
    by_cases hu : u = ⊤
    · subst hu
      convert isClosed_univ using 1
      ext p
      simp
    · convert hr_closed using 1
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, ρ]
      split_ifs with h
      · exact iff_of_true bot_le h
      · exact iff_of_false (fun htop => hu (top_unique htop)) h
  have hρ_idem : ∀ x y : X, ρ x y = ⨅ z : X, (ρ x z + ρ z y) := by
    intro x y
    by_cases hxy : r x y
    · have hρxy : ρ x y = 0 := by simp [ρ, hxy]
      rw [hρxy]
      obtain ⟨z, hxz, hzy⟩ := (hr_idem x y).mp hxy
      refine le_antisymm bot_le ?_
      refine le_trans (iInf_le (fun z => ρ x z + ρ z y) z) ?_
      simp [ρ, hxz, hzy]
    · have hρxy : ρ x y = ⊤ := by simp [ρ, hxy]
      rw [hρxy]
      refine le_antisymm (le_iInf fun z => ?_) le_top
      by_cases hxz : r x z
      · have hzy : ¬ r z y := fun hzy => hxy ((hr_idem x y).mpr ⟨z, hxz, hzy⟩)
        simp [ρ, hxz, hzy]
      · simp [ρ, hxz]
  intro x y hxy
  have hne : ρ x y ≠ ⊤ := by
    simp [ρ, hxy]
  obtain ⟨a, haa, hadd⟩ := exists_zero_diag_add_eq_of_idempotent ρ hρ_cont hρ_idem x y hne
  have hρxy0 : ρ x y = 0 := by simp [ρ, hxy]
  rw [hρxy0] at hadd
  have hρxa0 : ρ x a = 0 := (add_eq_zero.mp hadd.symm).1
  have hρay0 : ρ a y = 0 := (add_eq_zero.mp hadd.symm).2
  have h_of_zero : ∀ u v : X, ρ u v = 0 → r u v := by
    intro u v huv
    by_contra hnr
    simp [ρ, hnr] at huv
  exact ⟨a, h_of_zero x a hρxa0, h_of_zero a a haa, h_of_zero a y hρay0⟩

end Papers.arxiv_2408_07039
