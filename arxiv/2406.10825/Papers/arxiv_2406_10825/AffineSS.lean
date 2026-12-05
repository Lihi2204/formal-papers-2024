module

public import Papers.arxiv_2406_10825.Engines

/-!
# Affine Solomon-Stiffler Codes (`arXiv:2406.10825`, Section 2)

Formalizes Section 2 (`main.tex`, lines 139–238, excluding
Table 1) of Hao Chen, *Griesmer and Optimal Linear Codes from the Affine Solomon-Stiffler
Construction*: spanning property of complement coordinates, parameters and weight bound,
Griesmer-defect distance bound, defect bounds, infinite families, worked examples, and
documented source discrepancies with concrete counterexamples and repaired formulations.

## Main declarations

* `Papers.arxiv_2406_10825.lemma_one_not_subset_hyperplane`,
  `Papers.arxiv_2406_10825.theorem_one_affine_ss`,
  `Papers.arxiv_2406_10825.lemma_two_optimal_dist_le`.
* `Papers.arxiv_2406_10825.theorem_two_part1`,
  `Papers.arxiv_2406_10825.theorem_two_part2`,
  `Papers.arxiv_2406_10825.theorem_two_part3_counterexample`,
  `Papers.arxiv_2406_10825.exists_blocks_orderEmb`,
  `Papers.arxiv_2406_10825.sum_level_card_sub_one_eq`,
  `Papers.arxiv_2406_10825.theorem_two_part3_repaired`.
* `Papers.arxiv_2406_10825.corollary_one_family`,
  `Papers.arxiv_2406_10825.corollary_two_counterexample`,
  `Papers.arxiv_2406_10825.corollary_two_repaired`.
* `Papers.arxiv_2406_10825.example_one_part1`,
  `Papers.arxiv_2406_10825.example_one_part2_counterexample`,
  `Papers.arxiv_2406_10825.example_one_part2_repaired`,
  `Papers.arxiv_2406_10825.example_two`, `Papers.arxiv_2406_10825.example_three`,
  `Papers.arxiv_2406_10825.example_four`.
* `Papers.arxiv_2406_10825.section_two_double_dim_counterexample`,
  `Papers.arxiv_2406_10825.section_two_double_dim_repaired`,
  `Papers.arxiv_2406_10825.joint_witness_theorem_two_part3_corollary_two`.

## Source correspondence

* `main.tex` (Section 2, lines 139–238):
  `main.tex:149` (Lemma 1), `155` (Theorem 1), `169` (Lemma 2), `178–181` (Theorem 2),
  `200` (Corollary 1), `206–208` (Example 1), `215` (Corollary 2), `221–230` (Examples 2–4 &
  double-dimension family).

## Formalization Notes

1. **Theorem 2(3)** (`main.tex:181`): omits `s r ≤ q`; counterexample at `q = 2, k = 5`,
   `u = ![1, 1, 1, 1, 3]` (`Papers.arxiv_2406_10825.theorem_two_part3_counterexample`),
   repaired in `Papers.arxiv_2406_10825.theorem_two_part3_repaired`.
2. **Corollary 2** (`main.tex:215`): literal index inequality constrains gaps before rather than
   after the repeated block; counterexample at `q = 3, k = 25, u = ![2, 4, 6, 6, 7]`
   (`Papers.arxiv_2406_10825.corollary_two_counterexample`), repaired in
   `Papers.arxiv_2406_10825.corollary_two_repaired`.
3. **Example 1 part 2** (`main.tex:208`): lacks gap-2 guard after `m`; fails optimality at
   `q = 3, m = 2` (`Papers.arxiv_2406_10825.example_one_part2_counterexample`), repaired in
   `Papers.arxiv_2406_10825.example_one_part2_repaired` (defect `3`, optimal when
   `q = 2 ∨ 4 ≤ m`).
4. **Double-dimension family** (`main.tex:230`): at `s ≥ 3`, `(2*s - 2, s)` has length
   `q^(2*s-2) - q^s` (disproved at `q = 2, s = 3` in
   `Papers.arxiv_2406_10825.section_two_double_dim_counterexample`) and requires `3 ≤ s`
   (`s = 2` gives `n = 0`), while the `q`-copy repetition of `(2*s - 2, s - 1)` is optimal for
   `q ≤ s` (`Papers.arxiv_2406_10825.section_two_double_dim_repaired`).
-/

public section

open Finset Function TauCeti CodingTheory

namespace Papers.arxiv_2406_10825

/-! ### Internal helpers -/

section Helpers

private lemma two_mul_pow_le {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : 2 * q ^ k ≤ q ^ (k + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right (q ^ k) hq

private lemma sub_one_mul_pow (q k : ℕ) : (q - 1) * q ^ k = q ^ (k + 1) - q ^ k := by
  rw [Nat.sub_one_mul, pow_succ']

private lemma sub_sum3_eq {t a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hs : a + b + c ≤ t) : t - 1 - ((a - 1) + (b - 1) + (c - 1)) = t - c - b - a + 2 := by
  zify [ha, hb, hc, show 1 ≤ t by omega, show c ≤ t by omega, show b ≤ t - c by omega,
    show a ≤ t - c - b by omega, show (a - 1) + (b - 1) + (c - 1) ≤ t - 1 by omega]; ring

private lemma sub_sum4_eq {t a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hs : a + b + c + d ≤ t) :
    t - 1 - ((a - 1) + (b - 1) + (c - 1) + (d - 1)) = t - d - c - b - a + 3 := by
  zify [ha, hb, hc, hd, show 1 ≤ t by omega, show d ≤ t by omega, show c ≤ t - d by omega,
    show b ≤ t - d - c by omega, show a ≤ t - d - c - b by omega,
    show (a - 1) + (b - 1) + (c - 1) + (d - 1) ≤ t - 1 by omega]; ring

private lemma sub_four_assoc {t a b c d : ℕ} (hs : a + b + c + d ≤ t) :
    t - (a + b + c + d) = t - d - c - b - a := by
  zify [hs, show d ≤ t by omega, show c ≤ t - d by omega, show b ≤ t - d - c by omega,
    show a ≤ t - d - c - b by omega]; ring

private lemma card_filter_mem_submodule {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (W : Submodule F (Fin k → F)) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter fun x : Fin k → F ↦ x ∈ W).card = Fintype.card F ^ Module.finrank F W := by
  let e := LinearEquiv.ofFinrankEq W (Fin (Module.finrank F W) → F) (Module.finrank_fin_fun F).symm
  have hc : (Finset.univ.filter fun x : Fin k → F ↦ x ∈ W).card = Nat.card W := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [hc, Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_sdiff_submodule {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (H S : Submodule F (Fin k → F)) (hH : Module.finrank F H = k - 1) (hS : 1 ≤ Module.finrank F S)
    (hk : 1 ≤ k) [DecidablePred (· ∈ H)] [DecidablePred (· ∈ S)] :
    (Finset.univ.filter fun x : Fin k → F ↦ x ∈ S ∧ x ∉ H).card ≤
      (Fintype.card F - 1) * Fintype.card F ^ (Module.finrank F S - 1) := by
  by_cases hi : S ≤ H
  · rw [Finset.filter_eq_empty_iff.mpr fun x _ ⟨h1, h2⟩ ↦ h2 (hi h1)]; simp
  · have hsup_top : H ⊔ S = ⊤ := by
      by_contra hntop; have hlt := Submodule.finrank_lt hntop; rw [Module.finrank_fin_fun] at hlt
      have hle := Submodule.finrank_mono (le_sup_left : H ≤ H ⊔ S)
      exact hi (le_sup_right.trans
        (Submodule.eq_of_le_of_finrank_eq (le_sup_left : H ≤ H ⊔ S) (by omega)).symm.le)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq H S
    rw [hsup_top, finrank_top, Module.finrank_fin_fun] at hgrass
    have hcard_Si := card_filter_mem_submodule S
    have hcard_inf : (Finset.univ.filter fun x : Fin k → F ↦ x ∈ H ∧ x ∈ S).card =
        Fintype.card F ^ (Module.finrank F S - 1) := by
      let e := LinearEquiv.ofFinrankEq (↥(H ⊓ S)) (Fin (Module.finrank F ↥(H ⊓ S)) → F)
        (Module.finrank_fin_fun F).symm
      have hc : (Finset.univ.filter fun x : Fin k → F ↦ x ∈ H ∧ x ∈ S).card =
          Nat.card ↥(H ⊓ S) := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Submodule.mem_inf])
      rw [hc, Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin,
        show Module.finrank F ↥(H ⊓ S) = Module.finrank F S - 1 by omega]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun x : Fin k → F ↦ x ∈ S) (fun x ↦ x ∈ H)
    have hf1 : (Finset.univ.filter fun x : Fin k → F ↦ x ∈ S).filter (fun x ↦ x ∈ H) =
        Finset.univ.filter fun x : Fin k → F ↦ x ∈ H ∧ x ∈ S := by ext x; simp [and_comm]
    have hf2 : (Finset.univ.filter fun x : Fin k → F ↦ x ∈ S).filter (fun x ↦ ¬ x ∈ H) =
        Finset.univ.filter fun x : Fin k → F ↦ x ∈ S ∧ x ∉ H := by ext x; simp
    rw [hf1, hf2, hcard_Si, hcard_inf] at hpart
    have hmul := sub_one_mul_pow (Fintype.card F) (Module.finrank F S - 1)
    rw [Nat.sub_add_cancel hS] at hmul; omega

private lemma sub_one_sub_sum_eq_mul_qarySimplexLength {q k h : ℕ} (hq : 1 ≤ q) (u : Fin h → ℕ) :
    q ^ k - 1 - ∑ i : Fin h, (q ^ u i - 1) =
      (q - 1) * qarySimplexLength q k - (q - 1) * ∑ i : Fin h, qarySimplexLength q (u i) := by
  have htop : q ^ k - 1 = (q - 1) * qarySimplexLength q k := by
    have := sub_one_mul_qarySimplexLength_add_one hq k; omega
  have hsum : ∑ i : Fin h, (q ^ u i - 1) = (q - 1) * ∑ i : Fin h, qarySimplexLength q (u i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := sub_one_mul_qarySimplexLength_add_one hq (u i); omega
  rw [htop, hsum]

private lemma hammingMinDist_eq_of_isOptimalCodeParams {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {n k d : ℕ} (hk : 1 ≤ k) {C : LinearCode F ι}
    (hcard : Fintype.card ι = n) (hdim : Module.finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) (hopt : IsOptimalCodeParams F n k d) :
    (C : Set (ι → F)).hammingMinDist = d := by
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hd_le : d ≤ (C : Set (ι → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm
      (fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h))]
    exact fun c hc hc0 ↦ hdist c hc hc0
  have hmin : HasLinearCodeParams F n k (C : Set (ι → F)).hammingMinDist :=
    hasLinearCodeParams_of_fintype hcard C hdim fun c hc hc0 ↦
      Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0
  exact le_antisymm ((isOptimalCodeParams_iff_forall.mp hopt).2 _ hmin) hd_le

private lemma sum_filter_fiber_eq {h t : ℕ} {u : Fin h → ℕ} {v s : Fin t → ℕ}
    (hv_inj : Function.Injective v) (himg : Finset.univ.image u ⊆ Finset.univ.image v)
    (hs : ∀ r : Fin t, s r = (Finset.univ.filter fun i : Fin h ↦ u i = v r).card)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ P (u i)), f (u i) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ P (v r)), s r * f (v r) := by
  classical
  have hrhs : ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ P (v r)), s r * f (v r) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ P (v r)),
        ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i = v r), f (u i) :=
    Finset.sum_congr rfl fun r _ ↦ by
      have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i = v r), f (u i) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin h ↦ u i = v r), f (v r) :=
        Finset.sum_congr rfl fun i hi ↦ congrArg f (Finset.mem_filter.mp hi).2
      rw [hcon, Finset.sum_const, smul_eq_mul, hs r]
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter (fun r : Fin t ↦ P (v r))) : Set (Fin t))
      (fun r ↦ Finset.univ.filter fun i : Fin h ↦ u i = v r) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne <|
      hv_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbi : (Finset.univ.filter (fun r : Fin t ↦ P (v r))).biUnion
      (fun r ↦ Finset.univ.filter fun i : Fin h ↦ u i = v r) =
      Finset.univ.filter (fun i : Fin h ↦ P (u i)) := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hrP, hri⟩ ↦ hri ▸ hrP, fun hiP ↦ ?_⟩
    obtain ⟨r, _, hru⟩ := Finset.mem_image.mp (himg (Finset.mem_image_of_mem u (Finset.mem_univ i)))
    exact ⟨r, hru ▸ hiP, hru.symm⟩
  rw [hrhs, ← Finset.sum_biUnion hdisj, hbi]

/-- Canonical sorted block decomposition of `u : Fin h → ℕ` into strictly increasing distinct
levels `v : Fin t → ℕ` with positive multiplicities `s : Fin t → ℕ`. -/
theorem exists_blocks_orderEmb {q h : ℕ} (u : Fin h → ℕ) :
    ∃ (t : ℕ) (v s : Fin t → ℕ),
      StrictMono v ∧ Finset.univ.image v = Finset.univ.image u ∧
        (∀ r : Fin t, 1 ≤ s r) ∧
        (∀ r : Fin t, s r = (Finset.univ.filter fun i : Fin h ↦ u i = v r).card) ∧
        (∑ i : Fin h, q ^ (u i - 1) = ∑ r : Fin t, s r * q ^ (v r - 1)) ∧
        (∑ i : Fin h, qarySimplexLength q (u i) = ∑ r : Fin t, s r * qarySimplexLength q (v r)) ∧
        (∀ j : ℕ, ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ u i ≤ j), q ^ (u i - 1) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin t ↦ v r ≤ j), s r * q ^ (v r - 1)) := by
  let img := Finset.univ.image u; let v : Fin img.card → ℕ := img.orderEmbOfFin rfl
  let s : Fin img.card → ℕ := fun r ↦ (Finset.univ.filter fun i : Fin h ↦ u i = v r).card
  have hv_strict : StrictMono v := (img.orderEmbOfFin rfl).strictMono
  have himg_eq : Finset.univ.image v = img := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem img rfl r)
    (by rw [Finset.card_image_of_injective _ hv_strict.injective, Finset.card_univ,
      Fintype.card_fin])
  have hs_pos : ∀ r : Fin img.card, 1 ≤ s r := fun r ↦ by
    have hm := himg_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ r)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨img.card, v, s, hv_strict, himg_eq, hs_pos, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · simpa only [Finset.filter_true] using sum_filter_fiber_eq hv_strict.injective
      himg_eq.symm.subset (fun _ ↦ rfl) (fun _ ↦ True) (fun m ↦ q ^ (m - 1))
  · simpa only [Finset.filter_true] using sum_filter_fiber_eq hv_strict.injective
      himg_eq.symm.subset (fun _ ↦ rfl) (fun _ ↦ True) (qarySimplexLength q)
  · exact fun j ↦ sum_filter_fiber_eq hv_strict.injective himg_eq.symm.subset (fun _ ↦ rfl)
      (fun m ↦ m ≤ j) (fun m ↦ q ^ (m - 1))

private lemma unique_two_of_sum_sub_one_eq_one {t : ℕ} {s : Fin t → ℕ}
    (hs_pos : ∀ r : Fin t, 1 ≤ s r) (hsum : ∑ r : Fin t, (s r - 1) = 1) :
    ∃ j₀ : Fin t, s j₀ = 2 ∧ ∀ r : Fin t, r ≠ j₀ → s r = 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin t, s j₀ - 1 ≠ 0 := by
    by_contra hnot; push Not at hnot
    have hz : ∑ r : Fin t, (s r - 1) = 0 := Finset.sum_eq_zero fun r _ ↦ hnot r; omega
  have hle1 := (Finset.single_le_sum (f := fun r : Fin t ↦ s r - 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)).trans_eq hsum
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin t)) (fun r ↦ s r - 1)
    (Finset.mem_univ j₀)
  have hrest0 : ∑ r ∈ (Finset.univ : Finset (Fin t)).erase j₀, (s r - 1) = 0 := by omega
  refine ⟨j₀, by omega, fun r hr ↦ ?_⟩
  have hr0 := (Finset.sum_eq_zero_iff.mp hrest0) r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  have := hs_pos r; omega

private lemma sum_pow_sub_one_mul_lt_of_bound {q : ℕ} (hq : 2 ≤ q) (a b : ℕ) (hab : a + 3 ≤ b) :
    q ^ a + q ^ (a + 1) + q ^ (a + 2) < q ^ b := by
  have h1 : 1 + q < q ^ 2 := by rw [sq]; nlinarith
  have h2 : 2 * q ^ 2 ≤ q ^ 3 := two_mul_pow_le hq 2
  have hmul := Nat.mul_lt_mul_of_pos_right (by omega : 1 + q + q ^ 2 < q ^ 3)
    (Nat.pow_pos (by omega : 0 < q) (n := a))
  have hlhs : q ^ a + q ^ (a + 1) + q ^ (a + 2) = (1 + q + q ^ 2) * q ^ a := by
    rw [pow_succ, pow_add]; ring
  rw [hlhs]; exact hmul.trans_le (by
    rw [show q ^ 3 * q ^ a = q ^ (a + 3) from by rw [← pow_add, add_comm]]
    exact Nat.pow_le_pow_right (by omega) hab)

private lemma div_eq_one_of_bounds {x y : ℕ} (hy : 0 < y) (h1 : y ≤ x) (h2 : x < 2 * y) :
    x / y = 1 :=
  le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)))
    ((Nat.le_div_iff_mul_le hy).mpr (by omega))

private lemma repeat_copies_params {F : Type*} [Field F] [DecidableEq F] {r n k d : ℕ}
    (hr : 1 ≤ r) (hC : HasLinearCodeParams F n k d) : HasLinearCodeParams F (r * n) k (r * d) := by
  classical
  rw [hasLinearCodeParams_iff] at hC; obtain ⟨C, hdim, hdist⟩ := hC
  let f : (Fin n → F) →ₗ[F] (Fin n × Fin r → F) :=
    { toFun := fun v p ↦ v p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfinj : Function.Injective f := fun _ _ huv ↦ funext fun i ↦ congrFun huv (i, ⟨0, hr⟩)
  let D := C.map f
  have hDdim : Module.finrank F D = k := by
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hfinj C), hdim]
  have hDdist : ∀ y ∈ D, y ≠ 0 → r * d ≤ hammingNorm y := by
    rintro _ ⟨c, hc, rfl⟩ hc0
    have hc_ne : c ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
    have hflt : (Finset.univ.filter fun p : Fin n × Fin r ↦ f c p ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) ×ˢ (Finset.univ : Finset (Fin r)) := by
      ext ⟨i, j⟩; simp [f]
    rw [hammingNorm, hflt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← hammingNorm,
      mul_comm (hammingNorm c) r]
    exact Nat.mul_le_mul_left r (hdist c hc hc_ne)
  exact hasLinearCodeParams_of_fintype (by rw [Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm]) D hDdim hDdist

end Helpers

/-! ### Lemma 1, Theorem 1, and Lemma 2 -/

section CoreResults

/-- No `(k - 1)`-dimensional subspace of `Fin k → F` contains all vectors of
`SubspaceComplementCoord S` under positive subspace dimensions and Condition 2; equivalently, those
vectors span `Fin k → F` and the evaluation map `subspaceComplementEvalMap S` is injective. -/
theorem lemma_one_not_subset_hyperplane {F : Type*} [Field F] [Fintype F]
    {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    (∀ H : Submodule F (Fin k → F), Module.finrank F H = k - 1 →
      ¬ ∀ v : SubspaceComplementCoord S, v.1 ∈ H) ∧
      Submodule.span F {x : Fin k → F | ∃ v : SubspaceComplementCoord S, v.1 = x} = ⊤ ∧
      Function.Injective (subspaceComplementEvalMap S) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsum_lt := ((sum_pow_sub_one_lt_of_cond2 hq hcond2).2.2 hdim).1
  have hnoH : ∀ H : Submodule F (Fin k → F), Module.finrank F H = k - 1 →
      ¬ ∀ v : SubspaceComplementCoord S, v.1 ∈ H := by
    intro H hH hsub
    have hcard_H := card_filter_mem_submodule H; rw [hH] at hcard_H
    have hcard_compl : (Finset.univ.filter fun x : Fin k → F ↦ x ∉ H).card =
        (Fintype.card F - 1) * Fintype.card F ^ (k - 1) := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → F)))
        (fun x ↦ x ∈ H)
      rw [hcard_H, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
      have hmul := sub_one_mul_pow (Fintype.card F) (k - 1)
      rw [Nat.sub_add_cancel hk] at hmul; omega
    have hcov : Finset.univ.filter (fun x : Fin k → F ↦ x ∉ H) ⊆ Finset.univ.biUnion
        fun i : Fin h ↦ Finset.univ.filter fun x : Fin k → F ↦ x ∈ S i ∧ x ∉ H := fun x hx ↦ by
      have hxH : x ∉ H := (Finset.mem_filter.mp hx).2
      have hx0 : x ≠ 0 := fun h0 ↦ hxH (h0 ▸ H.zero_mem)
      by_contra hnot
      exact hxH (hsub ⟨x, hx0, fun i hi ↦ hnot (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi, hxH⟩⟩)⟩)
    have hmul_le : (Fintype.card F - 1) * Fintype.card F ^ (k - 1) ≤
        (Fintype.card F - 1) * ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1) := by
      rw [Finset.mul_sum]
      exact hcard_compl ▸ ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum fun i _ ↦ card_sdiff_submodule H (S i) hH (hdim i) hk)
    exact absurd (Nat.le_of_mul_le_mul_left hmul_le (by omega)) (not_le_of_gt hsum_lt)
  have hspan : Submodule.span F {x : Fin k → F | ∃ v : SubspaceComplementCoord S, v.1 = x} = ⊤ := by
    by_contra hne
    let W := Submodule.span F {x : Fin k → F | ∃ v : SubspaceComplementCoord S, v.1 = x}
    have hltW : Module.finrank F W < Module.finrank F (Fin k → F) := Submodule.finrank_lt hne
    have hqW := Submodule.finrank_quotient_add_finrank W; rw [Module.finrank_fin_fun] at hltW hqW
    have hqpos : 0 < Module.finrank F ((Fin k → F) ⧸ W) := by omega
    let b := Module.finBasis F ((Fin k → F) ⧸ W)
    let φ : (Fin k → F) →ₗ[F] F := (b.coord ⟨0, hqpos⟩).comp W.mkQ
    have hsurj : Function.Surjective φ := fun c ↦ by
      obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W (b ⟨0, hqpos⟩); exact ⟨c • v, by simp [φ, hv]⟩
    have hker_dim : Module.finrank F (LinearMap.ker φ) = k - 1 := by
      have hrk := φ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun] at hrk; omega
    exact hnoH (LinearMap.ker φ) hker_dim fun v ↦ by
      simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨v, rfl⟩)]
  have hinj : Function.Injective (subspaceComplementEvalMap S) := by
    rw [injective_iff_map_eq_zero]; intro a ha
    have hle : Submodule.span F {x : Fin k → F | ∃ v : SubspaceComplementCoord S, v.1 = x} ≤
        orthHyperplane a := Submodule.span_le.mpr fun _ ⟨v, hv⟩ ↦ by
      rw [← hv, SetLike.mem_coe, mem_orthHyperplane, ← subspaceComplementEvalMap_apply S a v, ha]
      rfl
    rw [hspan, top_le_iff] at hle
    ext i; exact (mem_orthHyperplane.mp (hle ▸ Submodule.mem_top :
      Pi.single i (1 : F) ∈ orthHyperplane a)).symm.trans (by simp [dotProduct_single]) |>.symm
  exact ⟨hnoH, hspan, hinj⟩

/-- Parameters, minimum distance lower bound, nonzero weight count bound, and existence witness
for `subspaceComplementCode S` under pairwise disjointness, positive dimensions, and
Condition 2. -/
theorem theorem_one_affine_ss {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) :
    let n := Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1)
    let d := (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1))
    Fintype.card (SubspaceComplementCoord S) = n ∧ Module.finrank F (subspaceComplementCode S) = k ∧
      d ≤ (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → d ≤ hammingNorm c) ∧
      nonzeroWeightCount (subspaceComplementCode S) ≤ 2 ^ h ∧ HasLinearCodeParams F n k d := by
  obtain ⟨hcard, hdimC, hdist, hwt, hparams⟩ := subspaceComplementCode_params hk hdisj hdim hcond2
  have hC_ne : subspaceComplementCode S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimC; omega
  have hd_min : (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)) ≤
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm
      (fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h))]
    exact fun c hc hc0 ↦ hdist c hc hc0
  exact ⟨hcard, hdimC, hd_min, hdist, hwt, hparams⟩

/-- For `1 ≤ k`, any `[n, k, ≥ d]_q` code bounds the distance `d'` of every linear `[n, k, ≥ d']_q`
code by `d + griesmerDefect (Fintype.card F) k d n`. -/
theorem lemma_two_optimal_dist_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k d : ℕ} (hk : 1 ≤ k) (hc : HasLinearCodeParams F n k d) :
    ∀ d' : ℕ, HasLinearCodeParams F n k d' → d' ≤ d + griesmerDefect (Fintype.card F) k d n :=
  fun _ hd' ↦ le_add_griesmerDefect_of_hasLinearCodeParams hk
    ((griesmerBound_le_minLinearCodeLength (F := F) hk).trans (minLinearCodeLength_le_of_exists hc))
    hd'

end CoreResults

/-! ### Theorem 2: Griesmer defect bounds and counterexample/repair for part 3 -/

section TheoremTwo

/-- When the subspace dimensions are strictly increasing (`StrictMono`), `subspaceComplementCode S`
is Griesmer (`griesmerDefect = 0`), its parameters are optimal, and its exact minimum distance
equals `d`. -/
theorem theorem_two_part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1))
    (hstrict : StrictMono (fun i : Fin h ↦ Module.finrank F (S i))) :
    let n := Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1)
    let d := (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1))
    griesmerDefect (Fintype.card F) k d n = 0 ∧ IsOptimalCodeParams F n k d ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist = d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, hu_le, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨hcard, hdimC, hdist, _, hparams⟩ := subspaceComplementCode_params hk hdisj hdim hcond2
  have hdef : griesmerDefect (Fintype.card F) k ((Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)))
      (Fintype.card F ^ k - 1 -
        ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1)) = 0 := by
    rw [sub_one_sub_sum_eq_mul_qarySimplexLength (by omega : 1 ≤ Fintype.card F)]
    exact griesmerDefect_ss_eq_zero_of_strictMono hq hk le_rfl hstrict hdim
      (fun i ↦ (hu_le i).trans (Nat.sub_le k 1)) (himp hdim).1.le
  have hlt_succ : Fintype.card F ^ k - 1 -
      ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      griesmerBound (Fintype.card F) k ((Fintype.card F - 1) * (Fintype.card F ^ (k - 1) -
        ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)) + 1) := by
    rw [griesmerDefect_def] at hdef
    have hlt := griesmerBound_lt_griesmerBound_succ (Fintype.card F) hk ((Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)))
    have hge := (griesmerBound_le_minLinearCodeLength (F := F) hk).trans
      (minLinearCodeLength_le_of_exists hparams)
    omega
  have hopt := isOptimalCodeParams_of_lt_griesmerBound hk hparams hlt_succ
  exact ⟨hdef, hopt, hammingMinDist_eq_of_isOptimalCodeParams hk hcard hdimC hdist hopt⟩

/-- When all `h` subspaces have the same dimension `u₀` with `1 ≤ h ≤ q`, `subspaceComplementCode S`
realizes `HasLinearCodeParams F n k d` and has Griesmer defect at most `h - 1`. -/
theorem theorem_two_part2 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h u₀ : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1))
    (hh : 1 ≤ h) (hhq : h ≤ Fintype.card F)
    (hconst : ∀ i : Fin h, Module.finrank F (S i) = u₀) :
    let n := Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1)
    let d := (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1))
    griesmerDefect (Fintype.card F) k d n ≤ h - 1 ∧ HasLinearCodeParams F n k d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, hu_le, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨_, _, _, _, hparams⟩ := subspaceComplementCode_params hk hdisj hdim hcond2
  let i₀ : Fin h := ⟨0, hh⟩
  have hsu1 : ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1) =
      h * Fintype.card F ^ (u₀ - 1) := by simp [hconst]
  have hss : ∑ i : Fin h, qarySimplexLength (Fintype.card F) (Module.finrank F (S i)) =
      h * qarySimplexLength (Fintype.card F) u₀ := by simp [hconst]
  have hdef := griesmerDefect_ss_le_of_const (e := Fintype.card F - 1) hq hk le_rfl hh hhq
    (hconst i₀ ▸ hdim i₀) ((hconst i₀ ▸ hu_le i₀).trans (Nat.sub_le k 1)) (hsu1 ▸ (himp hdim).1.le)
  rw [← hsu1, ← hss, ← sub_one_sub_sum_eq_mul_qarySimplexLength (by omega : 1 ≤ Fintype.card F)]
    at hdef
  exact ⟨hdef, hparams⟩

/-- Concrete counterexample on `ZMod 2` (`k = 5, h = 5`, `u = ![1, 1, 1, 1, 3]`) showing that
without the block-multiplicity bound `s r ≤ q`, the consecutive level gap `1 + 2 ≤ 3` gives
`g = (4 - 1) + (1 - 1) = 3` while `griesmerDefect 2 5 d n = 4`. -/
theorem theorem_two_part3_counterexample :
    ∃ S : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2),
      let u := fun i : Fin 5 ↦ Module.finrank (ZMod 2) (S i)
      let v : Fin 2 → ℕ := ![1, 3]; let s : Fin 2 → ℕ := ![4, 1]
      let n := Fintype.card (ZMod 2) ^ 5 - 1 - ∑ i : Fin 5, (Fintype.card (ZMod 2) ^ u i - 1)
      let d := (Fintype.card (ZMod 2) - 1) *
        (Fintype.card (ZMod 2) ^ (5 - 1) - ∑ i : Fin 5, Fintype.card (ZMod 2) ^ (u i - 1))
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ u = ![1, 1, 1, 1, 3] ∧
        (∀ i : Fin 5, 1 ≤ u i) ∧ Monotone u ∧
        ∑ i : Fin 5, (Fintype.card (ZMod 2) ^ u i - 1) <
          Fintype.card (ZMod 2) ^ 5 - Fintype.card (ZMod 2) ^ (5 - 1) ∧ v 0 + 2 ≤ v 1 ∧
        (∀ r : Fin 2, (Finset.univ.filter fun i : Fin 5 ↦ u i = v r).card = s r) ∧
        n = 20 ∧ d = 8 ∧ griesmerDefect (Fintype.card (ZMod 2)) 5 d n = 4 ∧
        ¬ griesmerDefect (Fintype.card (ZMod 2)) 5 d n ≤ ∑ r : Fin 2, (s r - 1) := by
  let w : Fin 4 → Fin 5 → ZMod 2 :=
    ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0]]
  let S4 : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    Submodule.pi Set.univ fun t : Fin 5 ↦ if 2 ≤ t.1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥
  let S : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2) := fun i ↦
    if hi : i.1 < 4 then Submodule.span (ZMod 2) {w ⟨i.1, hi⟩} else S4
  have hw_ne : ∀ i : Fin 4, w i ≠ 0 := fun i ↦ by fin_cases i <;> decide
  have hw_inj : Function.Injective w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hdisj_ww : ∀ i j : Fin 4, i ≠ j →
      Disjoint (Submodule.span (ZMod 2) {w i}) (Submodule.span (ZMod 2) {w j}) := by
    intro i j hij; rw [Submodule.disjoint_def]; intro x hxi hxj
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxi
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxj
    rcases hz2 a with rfl | rfl; · simp
    · rcases hz2 b with rfl | rfl
      · simp only [zero_smul, one_smul] at hb; exact absurd hb.symm (hw_ne i)
      · simp only [one_smul] at hb; exact absurd (hw_inj hb.symm) hij
  have hdisj_wS : ∀ i : Fin 4, Disjoint (Submodule.span (ZMod 2) {w i}) S4 := by
    intro i; rw [Submodule.disjoint_def]; intro x hxi hxS
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxi
    rcases hz2 a with rfl | rfl; · simp
    · rw [one_smul] at hxS
      have h0 := Submodule.mem_pi.mp hxS ⟨0, by decide⟩ (Set.mem_univ _)
      have h1 := Submodule.mem_pi.mp hxS ⟨1, by decide⟩ (Set.mem_univ _)
      simp only [show ¬ (2 : ℕ) ≤ 0 by decide, show ¬ (2 : ℕ) ≤ 1 by decide,
        ↓reduceIte, Submodule.mem_bot] at h0 h1; fin_cases i <;> simp [w] at h0 h1
  have hdim4 : Module.finrank (ZMod 2) S4 = 3 := by
    let e : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] ↥S4 :=
      { toFun := fun x ↦ ⟨fun t ↦ if ht : 2 ≤ t.1 then x ⟨t.1 - 2, by omega⟩ else 0,
          Submodule.mem_pi.mpr fun t _ ↦ by by_cases ht : 2 ≤ t.1 <;> simp [ht]⟩
        invFun := fun y t ↦ y.1 ⟨t.1 + 2, by have := t.2; omega⟩
        map_add' := fun _ _ ↦ Subtype.ext <| funext fun t ↦ by by_cases ht : 2 ≤ t.1 <;> simp [ht]
        map_smul' := fun _ _ ↦ Subtype.ext <| funext fun t ↦ by by_cases ht : 2 ≤ t.1 <;> simp [ht]
        left_inv := fun _ ↦ funext fun _ ↦ by simp
        right_inv := fun y ↦ Subtype.ext <| funext fun t ↦ by
          by_cases ht : 2 ≤ t.1
          · simp only [ht, ↓reduceDIte]; exact congrArg y.1 (Fin.ext (Nat.sub_add_cancel ht))
          · simp only [ht, ↓reduceDIte]
            have hm := Submodule.mem_pi.mp y.2 t (Set.mem_univ t)
            simp only [ht, ↓reduceIte, Submodule.mem_bot] at hm; exact hm.symm }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]
  have hu : (fun i : Fin 5 ↦ Module.finrank (ZMod 2) (S i)) = ![1, 1, 1, 1, 3] := by
    ext i; fin_cases i <;> simp [S, finrank_span_singleton (hw_ne _), hdim4]
  refine ⟨S, ?_, hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; by_cases hi : i.1 < 4 <;> by_cases hj : j.1 < 4
    · simp only [S, hi, hj, ↓reduceDIte]
      exact hdisj_ww ⟨i.1, hi⟩ ⟨j.1, hj⟩ fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [S, hi, hj, ↓reduceDIte]; exact hdisj_wS ⟨i.1, hi⟩
    · simp only [S, hi, hj, ↓reduceDIte]; exact (hdisj_wS ⟨j.1, hj⟩).symm
    · exact absurd (Fin.ext (by omega)) hij
  · rw [hu]; decide
  · rw [hu]; intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
      decide
  · rw [hu, ZMod.card]; norm_num [Fin.sum_univ_five]
  · decide
  · rw [hu]; decide
  · rw [hu, ZMod.card]; norm_num [Fin.sum_univ_five]
  · rw [hu, ZMod.card]; norm_num [Fin.sum_univ_five]
  · rw [hu, ZMod.card, griesmerDefect_def, griesmerBound_def]; norm_num [Fin.sum_univ_five,
      Finset.sum_range_succ]
  · rw [hu, ZMod.card, griesmerDefect_def, griesmerBound_def]; norm_num [Fin.sum_univ_five,
      Finset.sum_range_succ]

/-- For any strictly increasing level sequence `v : Fin t → ℕ` whose image equals
`Finset.univ.image u`, the sum of excess multiplicities `∑ r, (s r - 1)` equals
`h - (Finset.univ.image u).card`. -/
theorem sum_level_card_sub_one_eq {h t : ℕ} {u : Fin h → ℕ} {v : Fin t → ℕ}
    (hv_strict : StrictMono v) (himg : Finset.univ.image v = Finset.univ.image u) :
    ∑ r : Fin t, ((Finset.univ.filter fun i : Fin h ↦ u i = v r).card - 1) =
      h - (Finset.univ.image u).card := by
  let s : Fin t → ℕ := fun r ↦ (Finset.univ.filter fun i : Fin h ↦ u i = v r).card
  have hs_pos : ∀ r : Fin t, 1 ≤ s r := fun r ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_image_of_mem v (Finset.mem_univ r))
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hsum_s : ∑ r : Fin t, s r = h := by
    have hfib := sum_filter_fiber_eq hv_strict.injective himg.symm.subset (fun _ ↦ rfl)
      (fun _ ↦ True) (fun _ ↦ 1)
    simp only [Finset.filter_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hfib; exact hfib.symm
  have ht : t = (Finset.univ.image u).card := by
    rw [← himg, Finset.card_image_of_injective _ hv_strict.injective, Finset.card_univ,
      Fintype.card_fin]
  have hsum_add : ∑ r : Fin t, (s r - 1) + t = ∑ r : Fin t, s r := by
    conv_lhs => rhs; rw [show t = ∑ _r : Fin t, 1 by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel (hs_pos r)
  exact (Nat.eq_sub_of_add_eq (hsum_add.trans hsum_s)).trans (by rw [ht])

/-- **Repaired Theorem 2(3)**: when `u := fun i ↦ Module.finrank F (S i)` is monotone with each
block multiplicity at most `q` and consecutive distinct dimension levels separated by at least `2`,
`subspaceComplementCode S` has Griesmer defect at most `h - (Finset.univ.image u).card` and
realizes `HasLinearCodeParams F n k d`. -/
theorem theorem_two_part3_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 1 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1))
    (hmono : Monotone (fun i : Fin h ↦ Module.finrank F (S i)))
    (hmult : ∀ m : ℕ, (Finset.univ.filter fun i : Fin h ↦ Module.finrank F (S i) = m).card ≤
      Fintype.card F)
    (hgap : ∀ i j : Fin h, Module.finrank F (S i) < Module.finrank F (S j) →
      Module.finrank F (S i) + 2 ≤ Module.finrank F (S j)) :
    let u := fun i : Fin h ↦ Module.finrank F (S i)
    let n := Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ u i - 1)
    let d := (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (u i - 1))
    griesmerDefect (Fintype.card F) k d n ≤ h - (Finset.univ.image u).card ∧
      HasLinearCodeParams F n k d := by
  let u := fun i : Fin h ↦ Module.finrank F (S i)
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨_, hu_le, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨_, _, _, _, hparams⟩ := subspaceComplementCode_params hk hdisj hdim hcond2
  obtain ⟨t, v, s, hv_strict, himg_eq, hs_pos, hs_eq, hsum_pow, hsum_len, hfilter_pow⟩ :=
    exists_blocks_orderEmb (q := Fintype.card F) u
  have hv1 : ∀ r : Fin t, 1 ≤ v r := fun r ↦ by
    have hm := himg_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ r)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact hi ▸ (hdim ⟨0, Fin.pos i⟩).trans (hmono (Nat.zero_le i.1))
  have hgap' : ∀ r : Fin t, ∀ hr : r.1 + 1 < t, v r + 2 ≤ v ⟨r.1 + 1, hr⟩ := fun r hr ↦ by
    have hm1 := himg_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ r)
    have hm2 := himg_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ (⟨r.1 + 1, hr⟩ : Fin t))
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm2
    have hlt : u i < u j := by rw [hi, hj]; exact hv_strict (by change r.1 < r.1 + 1; omega)
    exact hi ▸ hj ▸ hgap i j hlt
  have hblk := griesmerDefect_ss_le_of_blocks (e := Fintype.card F - 1) hq hk le_rfl
    hv1 hs_pos (fun r ↦ hs_eq r ▸ hmult (v r)) hgap' hsum_pow hsum_len hfilter_pow hdim
    (fun i ↦ (hu_le i).trans (Nat.sub_le k 1)) (himp hdim).1.le
  rw [← hsum_pow, ← hsum_len,
    ← sub_one_sub_sum_eq_mul_qarySimplexLength (by omega : 1 ≤ Fintype.card F)] at hblk
  have hsum_id : ∑ r : Fin t, (s r - 1) = h - (Finset.univ.image u).card := by
    simp_rw [hs_eq]; exact sum_level_card_sub_one_eq hv_strict himg_eq
  rw [hsum_id] at hblk; exact ⟨hblk, hparams⟩

end TheoremTwo

/-! ### Corollaries 1 and 2 (including Corollary 2 counterexample and repair) -/

section Corollaries

/-- Infinite family of Griesmer-optimal `[q^(m+2) - q^m - q^2 - q + 2, m + 2,
(q - 1) * (q^(m+1) - q^(m-1) - q - 1)]_q` codes for `3 ≤ m`, realized by pairwise disjoint
subspaces of dimensions `(1, 2, m)` in `Fin (m + 2) → F`. -/
theorem corollary_one_family {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 3 ≤ m) :
    let q := Fintype.card F; let n := q ^ (m + 2) - q ^ m - q ^ 2 - q + 2
    let d := (q - 1) * (q ^ (m + 1) - q ^ (m - 1) - q - 1)
    ∃ S : Fin 3 → Submodule F (Fin (m + 2) → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        Module.finrank F (S 0) = 1 ∧ Module.finrank F (S 1) = 2 ∧ Module.finrank F (S 2) = m ∧
        Fintype.card (SubspaceComplementCoord S) = n ∧
        Module.finrank F (subspaceComplementCode S) = m + 2 ∧
        (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist = d ∧
        griesmerDefect q (m + 2) d n = 0 ∧ IsOptimalCodeParams F n (m + 2) d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨S, hdisj, h0, h1, h2⟩ := exists_three_subspaces_disjoint_one_two (F := F) (m := m)
    (by omega)
  have hdim : ∀ i : Fin 3, 1 ≤ Module.finrank F (S i) := fun i ↦ by
    fin_cases i <;> simp [h0, h1, h2]; omega
  have hstrict : StrictMono (fun i : Fin 3 ↦ Module.finrank F (S i)) := fun a b hab ↦ by
    change Module.finrank F (S a) < Module.finrank F (S b)
    fin_cases a <;> fin_cases b <;>
      [exact absurd hab (by decide); exact (by simp [h0, h1]);
        exact (by simp [h0, h2]; omega); exact absurd hab (by decide);
        exact absurd hab (by decide); exact (by simp [h1, h2]; omega);
        exact absurd hab (by decide); exact absurd hab (by decide); exact absurd hab (by decide)]
  let q := Fintype.card F; have hq_pos : 0 < q := by omega
  have hpow2 : 2 * q ^ 2 ≤ q ^ m :=
    (two_mul_pow_le hq 2 : 2 * q ^ 2 ≤ q ^ 3).trans (Nat.pow_le_pow_right hq_pos hm)
  have hq_lt2 : q < q ^ 2 := by rw [sq]; exact Nat.lt_mul_self_iff.mpr hq
  have h5 : q ^ (m + 1) ≤ q ^ (m + 2) - q ^ (m + 1) := by
    rw [← sub_one_mul_pow q (m + 1)]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h2m : 2 * q ^ m ≤ q ^ (m + 1) := two_mul_pow_le hq m
  have h6 : q ^ (m + 1) ≤ q ^ (m + 2) := Nat.pow_le_pow_right hq_pos (by omega)
  have hcond2 : ∑ i : Fin 3, (q ^ Module.finrank F (S i) - 1) < q ^ (m + 2) - q ^ (m + 2 - 1) := by
    rw [Fin.sum_univ_three, h0, h1, h2, pow_one, show m + 2 - 1 = m + 1 by omega]; omega
  have hn_eq : q ^ (m + 2) - 1 - ∑ i : Fin 3, (q ^ Module.finrank F (S i) - 1) =
      q ^ (m + 2) - q ^ m - q ^ 2 - q + 2 := by
    rw [Fin.sum_univ_three, h0, h1, h2, pow_one]
    exact sub_sum3_eq (by omega) (Nat.one_le_pow _ _ hq_pos) (Nat.one_le_pow _ _ hq_pos) (by omega)
  have hd_eq : (q - 1) * (q ^ (m + 2 - 1) - ∑ i : Fin 3, q ^ (Module.finrank F (S i) - 1)) =
      (q - 1) * (q ^ (m + 1) - q ^ (m - 1) - q - 1) := by
    rw [Fin.sum_univ_three, h0, h1, h2, show m + 2 - 1 = m + 1 by omega]
    simp only [Nat.sub_self, pow_zero, show (2 : ℕ) - 1 = 1 by decide, pow_one]; congr 1; omega
  obtain ⟨hcard, hdimC, _, _, _, _⟩ :=
    theorem_one_affine_ss (by omega : 1 ≤ m + 2) hdisj hdim hcond2
  obtain ⟨hdef, hopt, hmin⟩ := theorem_two_part1 (by omega : 1 ≤ m + 2) hdisj hdim hcond2 hstrict
  rw [hn_eq] at hcard hdef hopt; rw [hd_eq] at hdef hopt hmin
  exact ⟨S, hdisj, h0, h1, h2, hcard, hdimC, hmin, hdef, hopt⟩

/-- Concrete counterexample over `ZMod 3` (`k = 25, h = 5`, `u = ![2, 4, 6, 6, 7]`) showing that
the literal index inequality `u 0 ≤ u 1 - 2 ≤ u 2 - 4` with `2 ≤ u 0` and a unique block of size
`2` fails optimality because no gap-`2` condition holds after the repeated level `6`: a linear
`[n, 25, d + 1]_3` code exists. -/
theorem corollary_two_counterexample :
    ∃ S : Fin 5 → Submodule (ZMod 3) (Fin 25 → ZMod 3),
      let u := fun i : Fin 5 ↦ Module.finrank (ZMod 3) (S i)
      let n := Fintype.card (ZMod 3) ^ 25 - 1 - ∑ i : Fin 5, (Fintype.card (ZMod 3) ^ u i - 1)
      let d := (Fintype.card (ZMod 3) - 1) *
        (Fintype.card (ZMod 3) ^ (25 - 1) - ∑ i : Fin 5, Fintype.card (ZMod 3) ^ (u i - 1))
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        u = ![2, 4, 6, 6, 7] ∧ 2 ≤ u 0 ∧ u 0 ≤ u 1 - 2 ∧ u 1 - 2 ≤ u 2 - 4 ∧
        (5 - (Finset.univ.image u).card = 1) ∧
        ∑ i : Fin 5, (Fintype.card (ZMod 3) ^ u i - 1) <
          Fintype.card (ZMod 3) ^ 25 - Fintype.card (ZMod 3) ^ (25 - 1) ∧
        HasLinearCodeParams (ZMod 3) n 25 (d + 1) ∧ ¬ IsOptimalCodeParams (ZMod 3) n 25 d := by
  let u₀ : Fin 5 → ℕ := ![2, 4, 6, 6, 7]
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 3) (k := 25) (u := u₀)
    (by norm_num [u₀, Fin.sum_univ_five])
  have hu : (fun i : Fin 5 ↦ Module.finrank (ZMod 3) (S i)) = u₀ := funext hSdim
  have hn_val : Fintype.card (ZMod 3) ^ 25 - 1 -
      ∑ i : Fin 5, (Fintype.card (ZMod 3) ^ u₀ i - 1) = 847288605712 := by
    rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_five]
  have hd_val : (Fintype.card (ZMod 3) - 1) * (Fintype.card (ZMod 3) ^ (25 - 1) -
      ∑ i : Fin 5, Fintype.card (ZMod 3) ^ (u₀ i - 1)) = 564859070472 := by
    rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_five]
  let u' : Fin 5 → ℕ := ![8, 6, 4, 2, 1]; let c : Fin 5 → ℕ := ![1, 1, 2, 1, 2]
  obtain ⟨S', hiSup', hS'dim⟩ := exists_iSupIndep_subspaces (F := ZMod 3) (k := 25) (u := u')
    (by norm_num [u', Fin.sum_univ_five])
  have hcomp := hasLinearCodeParams_projective_sub_disjoint (F := ZMod 3) (k := 25) (h := 5)
    (by decide) 2 hiSup'.pairwiseDisjoint c (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by rw [hS'dim]; fin_cases j <;> decide)
    (by simp_rw [hS'dim]; rw [ZMod.card]; norm_num [c, u', Fin.sum_univ_five])
  have hsimp : ∀ m : ℕ, qarySimplexLength 3 m = (3 ^ m - 1) / 2 := fun m ↦ by
    have hs := sub_one_mul_qarySimplexLength_add_one (by decide : 1 ≤ 3) m; omega
  have hn' : 2 * qarySimplexLength (Fintype.card (ZMod 3)) 25 - ∑ j : Fin 5,
      c j * qarySimplexLength (Fintype.card (ZMod 3))
        (Module.finrank (ZMod 3) (S' j)) = 847288605712 := by
    simp_rw [hS'dim, ZMod.card, hsimp]; norm_num [c, u', Fin.sum_univ_five]
  have hd' : 2 * Fintype.card (ZMod 3) ^ (25 - 1) -
      ∑ j : Fin 5, c j * Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S' j) - 1) =
      564859070473 := by simp_rw [hS'dim, ZMod.card]; norm_num [c, u', Fin.sum_univ_five]
  rw [hn', hd'] at hcomp
  refine ⟨S, hiSup.pairwiseDisjoint, hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]; decide
  · rw [hu]; decide
  · rw [hu]; decide
  · rw [hu]; exact (by decide : 5 - (Finset.univ.image u₀).card = 1)
  · rw [hu, ZMod.card]; norm_num [u₀, Fin.sum_univ_five]
  · rw [hu, hn_val, hd_val]; exact hcomp
  · rw [hu, hn_val, hd_val]; intro hopt; exact (isOptimalCodeParams_iff.mp hopt).2 hcomp

/-- **Repaired Corollary 2**: if `1 ≤ h`, `∀ i, 2 ≤ u i`, exactly one dimension level repeats
once (`h - (Finset.univ.image u).card = 1`), and any level strictly above the repeated level is
at least `2` higher, then `subspaceComplementCode S` has Griesmer defect at most `1`, is
distance-optimal, and has exact minimum distance `d`. -/
theorem corollary_two_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k h : ℕ} (hk : 1 ≤ k) {S : Fin h → Submodule F (Fin k → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hdim : ∀ i : Fin h, 2 ≤ Module.finrank F (S i))
    (hcond2 : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1)) (hh : 1 ≤ h)
    (huniq : h - (Finset.univ.image (fun i : Fin h ↦ Module.finrank F (S i))).card = 1)
    (hgap : ∀ i j : Fin h, Module.finrank F (S i) = Module.finrank F (S j) → i ≠ j →
      ∀ m : Fin h, Module.finrank F (S i) < Module.finrank F (S m) →
        Module.finrank F (S i) + 2 ≤ Module.finrank F (S m)) :
    let u := fun i : Fin h ↦ Module.finrank F (S i)
    let n := Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ u i - 1)
    let d := (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (u i - 1))
    griesmerDefect (Fintype.card F) k d n ≤ 1 ∧ IsOptimalCodeParams F n k d ∧
      (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist = d := by
  let u := fun i : Fin h ↦ Module.finrank F (S i)
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdim1 : ∀ i : Fin h, 1 ≤ u i := fun i ↦ le_trans (by decide) (hdim i)
  obtain ⟨_, hu_le, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨hcard, hdimC, hdist, _, hparams⟩ := subspaceComplementCode_params hk hdisj hdim1 hcond2
  obtain ⟨t, v, s, hv_strict, himg_eq, hs_pos, hs_eq, hsum_pow, hsum_len, hfilter_pow⟩ :=
    exists_blocks_orderEmb (q := Fintype.card F) u
  have hv1 : ∀ r : Fin t, 1 ≤ v r := fun r ↦ by
    have hm := himg_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ r)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm; exact hi ▸ hdim1 i
  have hsum_one : ∑ r : Fin t, (s r - 1) = 1 :=
    (by simp_rw [hs_eq]; exact sum_level_card_sub_one_eq hv_strict himg_eq :
      ∑ r : Fin t, (s r - 1) = h - (Finset.univ.image u).card).trans huniq
  obtain ⟨j₀, hsj₀, hs_other⟩ := unique_two_of_sum_sub_one_eq_one hs_pos hsum_one
  have hgap' : ∀ hr : j₀.1 + 1 < t, v j₀ + 2 ≤ v ⟨j₀.1 + 1, hr⟩ := fun hr ↦ by
    obtain ⟨i₁, hi₁, i₂, hi₂, hij⟩ := Finset.one_lt_card.mp (by rw [← hs_eq j₀]; omega)
    have hi₁_eq : u i₁ = v j₀ := (Finset.mem_filter.mp hi₁).2
    have hi₂_eq : u i₂ = v j₀ := (Finset.mem_filter.mp hi₂).2
    obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp
      (himg_eq ▸ Finset.mem_image_of_mem v (Finset.mem_univ (⟨j₀.1 + 1, hr⟩ : Fin t)))
    have hlt : u i₁ < u m := by
      rw [hi₁_eq, hm_eq]; exact hv_strict (by change j₀.1 < j₀.1 + 1; omega)
    have hg := hgap i₁ i₂ (hi₁_eq.trans hi₂_eq.symm) hij m hlt
    change u i₁ + 2 ≤ u m at hg; rwa [hi₁_eq, hm_eq] at hg
  have hdef := griesmerDefect_ss_le_one_of_unique_two (e := Fintype.card F - 1) hq hk le_rfl
    hv1 hv_strict j₀ hsj₀ hs_other hgap' hsum_pow hsum_len hfilter_pow hdim1
    (fun i ↦ (hu_le i).trans (Nat.sub_le k 1)) (himp hdim1).1.le
  rw [← hsum_pow, ← hsum_len,
    ← sub_one_sub_sum_eq_mul_qarySimplexLength (by omega : 1 ≤ Fintype.card F)] at hdef
  have hdef' : griesmerDefect (Fintype.card F) k ((Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (u i - 1)))
      (Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ u i - 1)) ≤ 1 := hdef
  have hparams' : HasLinearCodeParams F
      (Fintype.card F ^ k - 1 - ∑ i : Fin h, (Fintype.card F ^ u i - 1)) k ((Fintype.card F - 1) *
        (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (u i - 1))) := hparams
  let i₀ : Fin h := ⟨0, hh⟩; have hk2 : 2 ≤ k := by have := hdim i₀; have := hu_le i₀; omega
  have hdvd : Fintype.card F ^ (2 - 1) ∣ (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (u i - 1)) :=
    dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow _ (by omega)) (Finset.dvd_sum fun i _ ↦
      pow_dvd_pow _ (by have hi := hdim i; change 2 ≤ u i at hi; omega))) _
  have hopt := isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (m := 2) (by decide) hk2
    hdvd hparams' (Nat.lt_succ_of_le hdef')
  exact ⟨hdef', hopt, hammingMinDist_eq_of_isOptimalCodeParams hk hcard hdimC hdist hopt⟩

end Corollaries

/-! ### Examples 1–4 and the double-dimension family -/

section Examples

/-- Local primality fact for `5` (`Field (ZMod 5)` in concrete examples). -/
local instance instFactPrimeFiveAffineSS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Local primality fact for `7` (`Field (ZMod 7)` in concrete examples). -/
local instance instFactPrimeSevenAffineSS : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- For `1 ≤ m`, `(4*m + 7, m, m + 1, m + 2, m + 3)` gives an infinite family of Griesmer-optimal
codes over any finite field `F`. -/
theorem example_one_part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) :
    let q := Fintype.card F
    let n := q ^ (4 * m + 7) - q ^ (m + 3) - q ^ (m + 2) - q ^ (m + 1) - q ^ m + 3
    let d := (q - 1) * (q ^ (4 * m + 6) - q ^ (m + 2) - q ^ (m + 1) - q ^ m - q ^ (m - 1))
    ∃ S : Fin 4 → Submodule F (Fin (4 * m + 7) → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (fun i : Fin 4 ↦ Module.finrank F (S i)) = ![m, m + 1, m + 2, m + 3] ∧
        Fintype.card (SubspaceComplementCoord S) = n ∧
        Module.finrank F (subspaceComplementCode S) = 4 * m + 7 ∧
        (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist = d ∧
        griesmerDefect q (4 * m + 7) d n = 0 ∧ IsOptimalCodeParams F n (4 * m + 7) d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let u₀ : Fin 4 → ℕ := ![m, m + 1, m + 2, m + 3]
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := F) (k := 4 * m + 7) (u := u₀)
    (by rw [Fin.sum_univ_four]; simp [u₀]; omega)
  have h0 := hSdim 0; have h1 := hSdim 1; have h2 := hSdim 2; have h3 := hSdim 3
  dsimp [u₀] at h0 h1 h2 h3
  have hdim : ∀ i : Fin 4, 1 ≤ Module.finrank F (S i) := fun i ↦ by
    rw [hSdim i]; fin_cases i <;> dsimp [u₀] <;> omega
  have hstrict : StrictMono (fun i : Fin 4 ↦ Module.finrank F (S i)) := fun a b hab ↦ by
    change Module.finrank F (S a) < Module.finrank F (S b)
    rw [hSdim a, hSdim b]; fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | (dsimp [u₀]; omega)
  let q := Fintype.card F; have hq_pos : 0 < q := by omega
  have hlt3 : q ^ m + q ^ (m + 1) + q ^ (m + 2) < q ^ (m + 3) :=
    sum_pow_sub_one_mul_lt_of_bound hq m (m + 3) le_rfl
  have hpow4 : 2 * q ^ (m + 3) ≤ q ^ (4 * m + 6) :=
    (two_mul_pow_le hq (m + 3) : 2 * q ^ (m + 3) ≤ q ^ (m + 4)).trans
      (Nat.pow_le_pow_right hq_pos (by omega))
  have ha1 := Nat.one_le_pow m q hq_pos; have ha2 := Nat.one_le_pow (m + 1) q hq_pos
  have ha3 := Nat.one_le_pow (m + 2) q hq_pos; have ha4 := Nat.one_le_pow (m + 3) q hq_pos
  have h5 : q ^ (4 * m + 6) ≤ q ^ (4 * m + 7) - q ^ (4 * m + 6) := by
    rw [← sub_one_mul_pow q (4 * m + 6)]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h6 : q ^ (4 * m + 6) ≤ q ^ (4 * m + 7) := Nat.pow_le_pow_right hq_pos (by omega)
  have hqm1_le : q ^ (m - 1) ≤ q ^ m := Nat.pow_le_pow_right hq_pos (by omega)
  have hcond2 : ∑ i : Fin 4, (q ^ Module.finrank F (S i) - 1) <
      q ^ (4 * m + 7) - q ^ (4 * m + 7 - 1) := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3, show 4 * m + 7 - 1 = 4 * m + 6 by omega]; omega
  have hn_eq : q ^ (4 * m + 7) - 1 - ∑ i : Fin 4, (q ^ Module.finrank F (S i) - 1) =
      q ^ (4 * m + 7) - q ^ (m + 3) - q ^ (m + 2) - q ^ (m + 1) - q ^ m + 3 := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; exact sub_sum4_eq ha1 ha2 ha3 ha4 (by omega)
  have hd_eq : (q - 1) * (q ^ (4 * m + 7 - 1) - ∑ i : Fin 4, q ^ (Module.finrank F (S i) - 1)) =
      (q - 1) * (q ^ (4 * m + 6) - q ^ (m + 2) - q ^ (m + 1) - q ^ m - q ^ (m - 1)) := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3, show 4 * m + 7 - 1 = 4 * m + 6 by omega,
      show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, Nat.add_sub_cancel]
    exact congrArg ((q - 1) * ·) (sub_four_assoc (by omega))
  obtain ⟨hcard, hdimC, _, _, _, _⟩ :=
    theorem_one_affine_ss (by omega : 1 ≤ 4 * m + 7) hiSup.pairwiseDisjoint hdim hcond2
  obtain ⟨hdef, hopt, hmin⟩ :=
    theorem_two_part1 (by omega : 1 ≤ 4 * m + 7) hiSup.pairwiseDisjoint hdim hcond2 hstrict
  rw [hn_eq] at hcard hdef hopt; rw [hd_eq] at hdef hopt hmin
  exact ⟨S, hiSup.pairwiseDisjoint, funext hSdim, hcard, hdimC, hmin, hdef, hopt⟩

/-- Concrete counterexample over `ZMod 3` at `m = 2` (`k = 11, u = ![2, 2, 3, 4]`, giving
`[177024, 11, 118014]_3`) showing that the second family of Example 1 fails optimality without an
extra guard: `[177023, 11, 118015]_3` exists and pads to `[177024, 11, 118015]_3`. -/
theorem example_one_part2_counterexample :
    ∃ S : Fin 4 → Submodule (ZMod 3) (Fin 11 → ZMod 3),
      let u := fun i : Fin 4 ↦ Module.finrank (ZMod 3) (S i)
      let n := Fintype.card (ZMod 3) ^ 11 - 1 - ∑ i : Fin 4, (Fintype.card (ZMod 3) ^ u i - 1)
      let d := (Fintype.card (ZMod 3) - 1) *
        (Fintype.card (ZMod 3) ^ (11 - 1) - ∑ i : Fin 4, Fintype.card (ZMod 3) ^ (u i - 1))
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ u = ![2, 2, 3, 4] ∧ n = 177024 ∧ d = 118014 ∧
        HasLinearCodeParams (ZMod 3) 177024 11 118014 ∧
        HasLinearCodeParams (ZMod 3) 177024 11 118015 ∧
        ¬ IsOptimalCodeParams (ZMod 3) 177024 11 118014 := by
  let u₀ : Fin 4 → ℕ := ![2, 2, 3, 4]
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 3) (k := 11) (u := u₀)
    (by norm_num [u₀, Fin.sum_univ_four])
  have hu : (fun i : Fin 4 ↦ Module.finrank (ZMod 3) (S i)) = u₀ := funext hSdim
  have hcond2 : ∑ i : Fin 4, (Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) (S i) - 1) <
      Fintype.card (ZMod 3) ^ 11 - Fintype.card (ZMod 3) ^ (11 - 1) := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_four]
  have hn_val : Fintype.card (ZMod 3) ^ 11 - 1 -
      ∑ i : Fin 4, (Fintype.card (ZMod 3) ^ u₀ i - 1) = 177024 := by
    rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_four]
  have hd_val : (Fintype.card (ZMod 3) - 1) * (Fintype.card (ZMod 3) ^ (11 - 1) -
      ∑ i : Fin 4, Fintype.card (ZMod 3) ^ (u₀ i - 1)) = 118014 := by
    rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_four]
  obtain ⟨_, _, _, _, _, hparams⟩ := theorem_one_affine_ss (by decide : 1 ≤ 11)
    hiSup.pairwiseDisjoint (fun i ↦ by rw [hSdim i]; fin_cases i <;> decide) hcond2
  simp_rw [hSdim] at hparams; rw [hn_val, hd_val] at hparams
  let u' : Fin 3 → ℕ := ![1, 1, 5]; let c : Fin 3 → ℕ := ![1, 1, 1]
  obtain ⟨S', hiSup', hS'dim⟩ := exists_iSupIndep_subspaces (F := ZMod 3) (k := 11) (u := u')
    (by norm_num [u', Fin.sum_univ_three])
  have hcomp := hasLinearCodeParams_projective_sub_disjoint (F := ZMod 3) (k := 11) (h := 3)
    (by decide) 2 hiSup'.pairwiseDisjoint c (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by rw [hS'dim]; fin_cases j <;> decide)
    (by simp_rw [hS'dim]; rw [ZMod.card]; norm_num [c, u', Fin.sum_univ_three])
  have hsimp : ∀ r : ℕ, qarySimplexLength 3 r = (3 ^ r - 1) / 2 := fun r ↦ by
    have hs := sub_one_mul_qarySimplexLength_add_one (by decide : 1 ≤ 3) r; omega
  have hn' : 2 * qarySimplexLength (Fintype.card (ZMod 3)) 11 - ∑ j : Fin 3,
      c j * qarySimplexLength (Fintype.card (ZMod 3))
        (Module.finrank (ZMod 3) (S' j)) = 177023 := by
    simp_rw [hS'dim, ZMod.card, hsimp]; norm_num [c, u', Fin.sum_univ_three]
  have hd' : 2 * Fintype.card (ZMod 3) ^ (11 - 1) -
      ∑ j : Fin 3, c j * Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S' j) - 1) = 118015 := by
    simp_rw [hS'dim, ZMod.card]; norm_num [c, u', Fin.sum_univ_three]
  rw [hn', hd'] at hcomp
  have hpad : HasLinearCodeParams (ZMod 3) 177024 11 118015 := hcomp.mono_length (by decide)
  exact ⟨S, hiSup.pairwiseDisjoint, hu, hu ▸ hn_val, hu ▸ hd_val, hparams, hpad,
    fun hopt ↦ (isOptimalCodeParams_iff.mp hopt).2 hpad⟩

private lemma example_one_part2_defect_sum {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) {u : Fin 4 → ℕ}
    (hu : ∀ i : Fin 4, u i = (![m, m, m + 1, m + 2] : Fin 4 → ℕ) i) :
    ∑ j ∈ Finset.Ico 1 (4 * m + 3), ((q - 1) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j = 3 := by
  have hqm : q ^ m = q * q ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hqm1 : q ^ (m + 1) = q ^ 2 * q ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have hqm2 : q ^ (m + 2) = q ^ 3 * q ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have hqm3 : q ^ (m + 3) = q ^ 4 * q ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have hqm_pos : 0 < q ^ (m - 1) := Nat.pow_pos (by omega)
  have hq2_ge : q + 2 ≤ q ^ 2 := by rw [sq]; nlinarith
  have hq3_2 : 2 * q ^ 3 ≤ q ^ 4 := two_mul_pow_le hq 3
  have hq2_3 : 2 * q ^ 2 ≤ q ^ 3 := two_mul_pow_le hq 2
  have hq3_le4 : q ^ 3 ≤ q ^ 4 := by omega
  have hnum_all : (q - 1) * (q ^ (m - 1) + q ^ (m - 1) + q ^ m + q ^ (m + 1)) =
      (q ^ 3 + q - 2) * q ^ (m - 1) := by
    rw [hqm, hqm1]; zify [show 1 ≤ q by omega, show 2 ≤ q ^ 3 + q by omega]; ring
  let term : ℕ → ℕ := fun j ↦
    ((q - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ u i ≤ j), q ^ (u i - 1)) / q ^ j
  have hsplit : Finset.Ico 1 (4 * m + 3) =
      Finset.Ico 1 m ∪ {m, m + 1, m + 2} ∪ Finset.Ico (m + 3) (4 * m + 3) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have h0_lo : ∑ j ∈ Finset.Ico 1 m, term j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    have hjm := (Finset.mem_Ico.mp hj).2
    have hflt : (Finset.univ.filter fun i : Fin 4 ↦ u i ≤ j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by rw [hu i]; fin_cases i <;> simp <;> omega
    simp [term, hflt]
  have h0_hi : ∑ j ∈ Finset.Ico (m + 3) (4 * m + 3), term j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Nat.div_eq_of_lt <| by
      have hj_lo := (Finset.mem_Ico.mp hj).1
      have hflt : (Finset.univ.filter fun i : Fin 4 ↦ u i ≤ j) = Finset.univ :=
        Finset.filter_eq_self.mpr fun i _ ↦ by rw [hu i]; fin_cases i <;> simp <;> omega
      change ((q - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ u i ≤ j),
        q ^ (u i - 1)) < q ^ j
      rw [hflt, Fin.sum_univ_four, hu 0, hu 1, hu 2, hu 3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
      exact (hnum_all ▸ hqm3 ▸ Nat.mul_lt_mul_of_pos_right (by omega : q ^ 3 + q - 2 < q ^ 4)
        hqm_pos).trans_le (Nat.pow_le_pow_right (by omega) hj_lo)
  have h_m : term m = 1 := by
    have hflt : (Finset.univ.filter fun i : Fin 4 ↦ u i ≤ m) = {0, 1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hu i]; fin_cases i <;> simp
    dsimp only [term]; rw [hflt, Finset.sum_pair (by decide), hu 0, hu 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (q - 1) * (q ^ (m - 1) + q ^ (m - 1)) = (2 * q - 2) * q ^ (m - 1) by
      zify [show 1 ≤ q by omega, show 2 ≤ 2 * q by omega]; ring]
    refine div_eq_one_of_bounds (Nat.pow_pos (by omega))
      (by rw [hqm]; exact Nat.mul_le_mul_right _ (by omega)) ?_
    rw [hqm, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by omega : 2 * q - 2 < 2 * q) hqm_pos
  have h_m1 : term (m + 1) = 1 := by
    have hflt : (Finset.univ.filter fun i : Fin 4 ↦ u i ≤ m + 1) = {0, 1, 2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hu i]; fin_cases i <;> simp
    dsimp only [term]; rw [hflt, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hu 0, hu 1, hu 2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.add_sub_cancel]
    rw [show (q - 1) * (q ^ (m - 1) + (q ^ (m - 1) + q ^ m)) = (q ^ 2 + q - 2) * q ^ (m - 1) by
      rw [hqm]; zify [show 1 ≤ q by omega, show 2 ≤ q ^ 2 + q by omega]; ring]
    refine div_eq_one_of_bounds (Nat.pow_pos (by omega))
      (by rw [hqm1]; exact Nat.mul_le_mul_right _ (by omega)) ?_
    rw [hqm1, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega : q ^ 2 + q - 2 < 2 * q ^ 2) hqm_pos
  have h_m2 : term (m + 2) = 1 := by
    have hflt : (Finset.univ.filter fun i : Fin 4 ↦ u i ≤ m + 2) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ by rw [hu i]; fin_cases i <;> simp
    dsimp only [term]; rw [hflt, Fin.sum_univ_four, hu 0, hu 1, hu 2, hu 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]; rw [hnum_all]
    refine div_eq_one_of_bounds (Nat.pow_pos (by omega))
      (by rw [hqm2]; exact Nat.mul_le_mul_right _ (by omega)) ?_
    rw [hqm2, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega : q ^ 3 + q - 2 < 2 * q ^ 3) hqm_pos
  change ∑ j ∈ Finset.Ico 1 (4 * m + 3), term j = 3
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
        Finset.mem_singleton] at hj1 hj2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at hj1 hj2; omega),
    h0_lo, h0_hi, zero_add, add_zero, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, h_m, h_m1, h_m2]; norm_num

/-- **Repaired Example 1 part 2**: for `2 ≤ m`, `(4*m + 3, m, m, m + 1, m + 2)` realizes an
affine Solomon-Stiffler `[q^(4*m+3) - q^(m+2) - q^(m+1) - 2*q^m + 3, 4*m + 3,
(q - 1) * (q^(4*m+2) - q^(m+1) - q^m - 2*q^(m-1))]_q` code of Griesmer defect `3`, which is
distance-optimal whenever `Fintype.card F = 2 ∨ 4 ≤ m`. -/
theorem example_one_part2_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) :
    let q := Fintype.card F
    let n := q ^ (4 * m + 3) - q ^ (m + 2) - q ^ (m + 1) - 2 * q ^ m + 3
    let d := (q - 1) * (q ^ (4 * m + 2) - q ^ (m + 1) - q ^ m - 2 * q ^ (m - 1))
    ∃ S : Fin 4 → Submodule F (Fin (4 * m + 3) → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (fun i : Fin 4 ↦ Module.finrank F (S i)) = ![m, m, m + 1, m + 2] ∧
        Fintype.card (SubspaceComplementCoord S) = n ∧
        Module.finrank F (subspaceComplementCode S) = 4 * m + 3 ∧
        HasLinearCodeParams F n (4 * m + 3) d ∧ griesmerDefect q (4 * m + 3) d n ≤ 3 ∧
        ((q = 2 ∨ 4 ≤ m) → IsOptimalCodeParams F n (4 * m + 3) d) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let u₀ : Fin 4 → ℕ := ![m, m, m + 1, m + 2]
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := F) (k := 4 * m + 3) (u := u₀)
    (by rw [Fin.sum_univ_four]; simp [u₀]; omega)
  have h0 := hSdim 0; have h1 := hSdim 1; have h2 := hSdim 2; have h3 := hSdim 3
  dsimp [u₀] at h0 h1 h2 h3
  have hdim : ∀ i : Fin 4, 1 ≤ Module.finrank F (S i) := fun i ↦ by
    rw [hSdim i]; fin_cases i <;> dsimp [u₀] <;> omega
  let q := Fintype.card F; have hq_pos : 0 < q := by omega
  have hpow4 : 4 * q ^ (m + 2) ≤ q ^ (4 * m + 2) :=
    (Nat.mul_le_mul_right _ (by rw [sq]; nlinarith : 4 ≤ q ^ 2)).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hq_pos (by omega))
  have hqm_le2 := Nat.pow_le_pow_right hq_pos (show m ≤ m + 2 by omega)
  have hqm1_le2 := Nat.pow_le_pow_right hq_pos (show m + 1 ≤ m + 2 by omega)
  have ha1 := Nat.one_le_pow m q hq_pos; have ha2 := Nat.one_le_pow (m + 1) q hq_pos
  have ha3 := Nat.one_le_pow (m + 2) q hq_pos
  have h5 : q ^ (4 * m + 2) ≤ q ^ (4 * m + 3) - q ^ (4 * m + 2) := by
    rw [← sub_one_mul_pow q (4 * m + 2)]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h6 : q ^ (4 * m + 2) ≤ q ^ (4 * m + 3) := Nat.pow_le_pow_right hq_pos (by omega)
  have hqm1_le : q ^ (m - 1) ≤ q ^ m := Nat.pow_le_pow_right hq_pos (by omega)
  have hcond2 : ∑ i : Fin 4, (q ^ Module.finrank F (S i) - 1) <
      q ^ (4 * m + 3) - q ^ (4 * m + 3 - 1) := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3, show 4 * m + 3 - 1 = 4 * m + 2 by omega]; omega
  have hn_eq : q ^ (4 * m + 3) - 1 - ∑ i : Fin 4, (q ^ Module.finrank F (S i) - 1) =
      q ^ (4 * m + 3) - q ^ (m + 2) - q ^ (m + 1) - 2 * q ^ m + 3 := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    have hs := sub_sum4_eq ha1 ha1 ha2 ha3 (by omega : q ^ m + q ^ m + q ^ (m + 1) + q ^ (m + 2) ≤
      q ^ (4 * m + 3))
    rw [hs]; congr 1; omega
  have hd_eq : (q - 1) * (q ^ (4 * m + 3 - 1) - ∑ i : Fin 4, q ^ (Module.finrank F (S i) - 1)) =
      (q - 1) * (q ^ (4 * m + 2) - q ^ (m + 1) - q ^ m - 2 * q ^ (m - 1)) := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3, show 4 * m + 3 - 1 = 4 * m + 2 by omega,
      show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel]
    have hs := sub_four_assoc (t := q ^ (4 * m + 2)) (by omega :
      q ^ (m - 1) + q ^ (m - 1) + q ^ m + q ^ (m + 1) ≤ q ^ (4 * m + 2))
    congr 1; omega
  obtain ⟨_, hu_le, himp⟩ := sum_pow_sub_one_lt_of_cond2 hq hcond2
  obtain ⟨hcard, hdimC, _, _, _, hparams⟩ :=
    theorem_one_affine_ss (by omega : 1 ≤ 4 * m + 3) hiSup.pairwiseDisjoint hdim hcond2
  rw [hn_eq] at hcard hparams; rw [hd_eq] at hparams
  have hdef_id := griesmerDefect_ss_add (e := q - 1) hq (by omega : 1 ≤ 4 * m + 3)
    (u := fun i : Fin 4 ↦ Module.finrank F (S i)) hdim
    (fun i ↦ (hu_le i).trans (Nat.sub_le _ 1)) (himp hdim).1.le
  rw [← sub_one_sub_sum_eq_mul_qarySimplexLength (by omega : 1 ≤ q), hn_eq, hd_eq] at hdef_id
  have hdef_eq : griesmerDefect q (4 * m + 3)
      ((q - 1) * (q ^ (4 * m + 2) - q ^ (m + 1) - q ^ m - 2 * q ^ (m - 1)))
      (q ^ (4 * m + 3) - q ^ (m + 2) - q ^ (m + 1) - 2 * q ^ m + 3) = 3 := by
    rw [griesmerDefect_def, ← hdef_id, example_one_part2_defect_sum hq hm hSdim,
      Nat.add_sub_cancel_left]
  refine ⟨S, hiSup.pairwiseDisjoint, funext hSdim, hcard, hdimC, hparams, hdef_eq.le, fun hcase ↦
    ?_⟩
  have hdvd : q ^ (4 - 1) ∣
      (q - 1) * (q ^ (4 * m + 2) - q ^ (m + 1) - q ^ m - 2 * q ^ (m - 1)) := by
    rcases hcase with hq2 | hm4
    · have hq2' : q = 2 := hq2
      have ha : 2 * q ^ (m - 1) = q ^ m := by
        rw [← hq2', ← pow_succ', Nat.sub_add_cancel (by omega)]
      have hb : q ^ m + q ^ m = q ^ (m + 1) := by
        rw [← two_mul, show (2 : ℕ) * q ^ m = q * q ^ m by rw [hq2'], ← pow_succ']
      have hc : q ^ (m + 1) + q ^ (m + 1) = q ^ (m + 2) := by
        rw [← two_mul, show (2 : ℕ) * q ^ (m + 1) = q * q ^ (m + 1) by rw [hq2'], ← pow_succ']
      rw [show q ^ (4 * m + 2) - q ^ (m + 1) - q ^ m - 2 * q ^ (m - 1) =
        q ^ (4 * m + 2) - q ^ (m + 2) by omega]
      exact dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow q (by omega))
        (pow_dvd_pow q (by omega))) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_sub (Nat.dvd_sub (Nat.dvd_sub
        (pow_dvd_pow q (by omega)) (pow_dvd_pow q (by omega)))
        (pow_dvd_pow q (by omega))) (dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) 2)) _
  exact isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (m := 4) (by decide) (by omega)
    hdvd hparams (by rw [hdef_eq]; decide)

/-- Binary Griesmer-optimal `[20, 5, 9]_2` code from `(5, 1, 2, 3)`. -/
theorem example_two :
    ∃ S : Fin 3 → Submodule (ZMod 2) (Fin 5 → ZMod 2),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        Module.finrank (ZMod 2) (S 0) = 1 ∧ Module.finrank (ZMod 2) (S 1) = 2 ∧
        Module.finrank (ZMod 2) (S 2) = 3 ∧ Fintype.card (SubspaceComplementCoord S) = 20 ∧
        Module.finrank (ZMod 2) (subspaceComplementCode S) = 5 ∧
        (subspaceComplementCode S : Set (SubspaceComplementCoord S → ZMod 2)).hammingMinDist = 9 ∧
        griesmerDefect (Fintype.card (ZMod 2)) 5 9 20 = 0 ∧
        IsOptimalCodeParams (ZMod 2) 20 5 9 := by
  simpa [ZMod.card] using corollary_one_family (F := ZMod 2) (m := 3) le_rfl

/-- Ternary-counterpart almost-optimal `[36, 2, 30]_7` code from `(2, 1, 1)` over `ZMod 7`. -/
theorem example_three :
    ∃ S : Fin 2 → Submodule (ZMod 7) (Fin 2 → ZMod 7),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        Module.finrank (ZMod 7) (S 0) = 1 ∧ Module.finrank (ZMod 7) (S 1) = 1 ∧
        Fintype.card (SubspaceComplementCoord S) = 36 ∧
        Module.finrank (ZMod 7) (subspaceComplementCode S) = 2 ∧
        HasLinearCodeParams (ZMod 7) 36 2 30 ∧ IsAlmostOptimalCodeParams (ZMod 7) 36 2 30 := by
  let u₀ : Fin 2 → ℕ := ![1, 1]
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 7) (k := 2) (u := u₀)
    (by decide)
  have hcond2 : ∑ i : Fin 2, (Fintype.card (ZMod 7) ^ Module.finrank (ZMod 7) (S i) - 1) <
      Fintype.card (ZMod 7) ^ 2 - Fintype.card (ZMod 7) ^ (2 - 1) := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_two]
  obtain ⟨hcard, hdimC, _, _, _, hparams⟩ := theorem_one_affine_ss (by decide : 1 ≤ 2)
    hiSup.pairwiseDisjoint (fun i ↦ by rw [hSdim i]; fin_cases i <;> decide) hcond2
  have hn_val : Fintype.card (ZMod 7) ^ 2 - 1 -
      ∑ i : Fin 2, (Fintype.card (ZMod 7) ^ Module.finrank (ZMod 7) (S i) - 1) = 36 := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_two]
  have hd_val : (Fintype.card (ZMod 7) - 1) * (Fintype.card (ZMod 7) ^ (2 - 1) -
      ∑ i : Fin 2, Fintype.card (ZMod 7) ^ (Module.finrank (ZMod 7) (S i) - 1)) = 30 := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_two]
  rw [hn_val] at hcard hparams; rw [hd_val] at hparams
  have h31 := hasLinearCodeParams_fin_two_of_le (F := ZMod 7) (n := 36) (d := 31)
    (by decide) (by decide) (by rw [ZMod.card]; decide)
  have h32 : ¬ HasLinearCodeParams (ZMod 7) 36 2 32 :=
    not_hasLinearCodeParams_of_lt_griesmerBound (by decide : 1 ≤ 2)
      (by rw [ZMod.card, griesmerBound_def]; norm_num [Finset.sum_range_succ])
  refine ⟨S, hiSup.pairwiseDisjoint, hSdim 0, hSdim 1, hcard, hdimC, hparams, ?_⟩
  rw [isAlmostOptimalCodeParams_iff]; exact ⟨hparams, h31, h32⟩

/-- Quinary Griesmer-optimal `[100, 3, 80]_5` code from `(3, 2)` over `ZMod 5`. -/
theorem example_four :
    ∃ S : Fin 1 → Submodule (ZMod 5) (Fin 3 → ZMod 5),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ Module.finrank (ZMod 5) (S 0) = 2 ∧
        Fintype.card (SubspaceComplementCoord S) = 100 ∧
        Module.finrank (ZMod 5) (subspaceComplementCode S) = 3 ∧
        (subspaceComplementCode S : Set (SubspaceComplementCoord S → ZMod 5)).hammingMinDist = 80 ∧
        griesmerDefect (Fintype.card (ZMod 5)) 3 80 100 = 0 ∧
        IsOptimalCodeParams (ZMod 5) 100 3 80 := by
  let u₀ : Fin 1 → ℕ := ![2]
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 5) (k := 3) (u := u₀)
    (by decide)
  have hdim : ∀ i : Fin 1, 1 ≤ Module.finrank (ZMod 5) (S i) := fun i ↦ by
    rw [hSdim i]; fin_cases i; decide
  have hcond2 : ∑ i : Fin 1, (Fintype.card (ZMod 5) ^ Module.finrank (ZMod 5) (S i) - 1) <
      Fintype.card (ZMod 5) ^ 3 - Fintype.card (ZMod 5) ^ (3 - 1) := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀]
  obtain ⟨hcard, hdimC, _, _, _, _⟩ :=
    theorem_one_affine_ss (by decide : 1 ≤ 3) hiSup.pairwiseDisjoint hdim hcond2
  obtain ⟨hdef, hopt, hmin⟩ := theorem_two_part1 (by decide : 1 ≤ 3) hiSup.pairwiseDisjoint hdim
    hcond2 (fun a b hab ↦ absurd hab (by omega))
  have hn_val : Fintype.card (ZMod 5) ^ 3 - 1 -
      ∑ i : Fin 1, (Fintype.card (ZMod 5) ^ Module.finrank (ZMod 5) (S i) - 1) = 100 := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀]
  have hd_val : (Fintype.card (ZMod 5) - 1) * (Fintype.card (ZMod 5) ^ (3 - 1) -
      ∑ i : Fin 1, Fintype.card (ZMod 5) ^ (Module.finrank (ZMod 5) (S i) - 1)) = 80 := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀]
  rw [hn_val] at hcard hdef hopt; rw [hd_val] at hdef hopt hmin
  exact ⟨S, hiSup.pairwiseDisjoint, hSdim 0, hcard, hdimC, hmin, hdef, hopt⟩

/-- Concrete counterexample at `q = 2, s = 3` showing that `(2*s - 2, s) = (4, 3)` has affine
Solomon-Stiffler length `n = 8 ≠ 12 = 2^4 - 2^2`. -/
theorem section_two_double_dim_counterexample :
    ∃ S : Fin 1 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ Module.finrank (ZMod 2) (S 0) = 3 ∧
        Fintype.card (SubspaceComplementCoord S) = 8 ∧
        Fintype.card (SubspaceComplementCoord S) ≠ 2 ^ 4 - 2 ^ 2 := by
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 2) (k := 4) (u := ![3])
    (by decide)
  have hcard : Fintype.card (SubspaceComplementCoord S) = 8 := by
    have h := card_subspaceComplementCoord hiSup.pairwiseDisjoint
    rw [Fin.sum_univ_one, hSdim 0, ZMod.card] at h; simp only [Matrix.cons_val_zero] at h; omega
  exact ⟨S, hiSup.pairwiseDisjoint, hSdim 0, hcard, by rw [hcard]; decide⟩

private lemma double_dim_single_base {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s u : ℕ} (hs : 3 ≤ s) (hu1 : 1 ≤ u) (huk : u ≤ 2 * s - 3) :
    let q := Fintype.card F; let k := 2 * (s - 1); let n := q ^ (2 * s - 2) - q ^ u
    let d := (q - 1) * (q ^ (2 * s - 3) - q ^ (u - 1))
    ∃ S : Fin 1 → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ Module.finrank F (S 0) = u ∧
        Fintype.card (SubspaceComplementCoord S) = n ∧
        Module.finrank F (subspaceComplementCode S) = k ∧
        (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist = d ∧
        griesmerDefect q k d n = 0 ∧ IsOptimalCodeParams F n k d ∧ HasLinearCodeParams F n k d := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let q := Fintype.card F; have hq_pos : 0 < q := by omega
  have hk_eq : 2 * (s - 1) = 2 * s - 2 := by omega
  have hk_sub : 2 * (s - 1) - 1 = 2 * s - 3 := by omega
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := F) (k := 2 * (s - 1))
    (u := ![u]) (by simp; omega)
  have h0 : Module.finrank F (S 0) = u := by simpa using hSdim 0
  have hdim : ∀ i : Fin 1, 1 ≤ Module.finrank F (S i) := fun i ↦ by fin_cases i; exact h0.symm ▸ hu1
  have hcond2 : ∑ i : Fin 1, (q ^ Module.finrank F (S i) - 1) <
      q ^ (2 * (s - 1)) - q ^ (2 * (s - 1) - 1) := by
    rw [Fin.sum_univ_one, h0, hk_sub, hk_eq]
    have h1 := Nat.one_le_pow u q hq_pos
    have h2 : q ^ u ≤ q ^ (2 * s - 3) := Nat.pow_le_pow_right hq_pos huk
    have h3 : q ^ (2 * s - 3) ≤ q ^ (2 * s - 2) - q ^ (2 * s - 3) := by
      rw [show 2 * s - 2 = (2 * s - 3) + 1 by omega, ← sub_one_mul_pow q (2 * s - 3)]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hn_eq : q ^ (2 * (s - 1)) - 1 - ∑ i : Fin 1, (q ^ Module.finrank F (S i) - 1) =
      q ^ (2 * s - 2) - q ^ u := by
    rw [Fin.sum_univ_one, h0, hk_eq]
    have h1 := Nat.one_le_pow u q hq_pos
    have h2 : q ^ u ≤ q ^ (2 * s - 2) := Nat.pow_le_pow_right hq_pos (by omega); omega
  have hd_eq : (q - 1) * (q ^ (2 * (s - 1) - 1) -
      ∑ i : Fin 1, q ^ (Module.finrank F (S i) - 1)) =
      (q - 1) * (q ^ (2 * s - 3) - q ^ (u - 1)) := by rw [Fin.sum_univ_one, h0, hk_sub]
  obtain ⟨hcard, hdimC, _, _, _, hparams⟩ :=
    theorem_one_affine_ss (by omega : 1 ≤ 2 * (s - 1)) hiSup.pairwiseDisjoint hdim hcond2
  obtain ⟨hdef, hopt, hmin⟩ := theorem_two_part1 (by omega : 1 ≤ 2 * (s - 1)) hiSup.pairwiseDisjoint
    hdim hcond2 (fun a b hab ↦ absurd hab (by omega))
  change _ = q ^ (2 * s - 2) - q ^ u at hn_eq
  rw [hn_eq] at hcard hdef hopt hparams; rw [hd_eq] at hdef hopt hmin hparams
  exact ⟨S, hiSup.pairwiseDisjoint, h0, hcard, hdimC, hmin, hdef, hopt, hparams⟩

private lemma double_dim_rep_defect {q s : ℕ} (hq : 2 ≤ q) (hs : 3 ≤ s) :
    griesmerDefect q (2 * (s - 1)) ((q - 1) * (q ^ (2 * s - 2) - q ^ (s - 1)))
      (q ^ (2 * s - 1) - q ^ s) = q - 1 := by
  have hq_pos : 0 < q := by omega
  have hn_mul : q * (q ^ (2 * s - 2) - q ^ (s - 1)) = q ^ (2 * s - 1) - q ^ s := by
    rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ',
      show 2 * s - 2 + 1 = 2 * s - 1 by omega, show s - 1 + 1 = s by omega]
  have hd_mul : q * ((q - 1) * (q ^ (2 * s - 3) - q ^ (s - 1 - 1))) =
      (q - 1) * (q ^ (2 * s - 2) - q ^ (s - 1)) := by
    rw [mul_left_comm, Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ',
      show 2 * s - 3 + 1 = 2 * s - 2 by omega, show s - 1 - 1 + 1 = s - 1 by omega]
  have hdef_id := griesmerDefect_ss_add (q := q) (e := q * (q - 1)) (k := 2 * (s - 1)) (h := 1)
    hq (by omega) (u := ![s - 1]) (fun i ↦ by fin_cases i; simp; omega)
    (fun i ↦ by fin_cases i; simp; omega)
    (by rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_zero]
        exact Nat.pow_le_pow_right hq_pos (by omega))
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hdef_id; simp only [Matrix.cons_val_zero] at hdef_id
  have hsub_simp : (q - 1) * qarySimplexLength q (2 * (s - 1)) -
      (q - 1) * qarySimplexLength q (s - 1) = q ^ (2 * s - 2) - q ^ (s - 1) := by
    have hss := sub_one_sub_sum_eq_mul_qarySimplexLength (q := q) (k := 2 * (s - 1)) (h := 1)
      (by omega : 1 ≤ q) ![s - 1]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hss
    have h1 := Nat.one_le_pow (s - 1) q hq_pos
    have h2 : q ^ (s - 1) ≤ q ^ (2 * (s - 1)) := Nat.pow_le_pow_right hq_pos (by omega)
    rw [← hss, show 2 * (s - 1) = 2 * s - 2 by omega]; omega
  have hn_id : q * (q - 1) * qarySimplexLength q (2 * (s - 1)) -
      q * (q - 1) * qarySimplexLength q (s - 1) = q ^ (2 * s - 1) - q ^ s := by
    rw [mul_assoc, mul_assoc, ← Nat.mul_sub_left_distrib, hsub_simp]; exact hn_mul
  have hd_id : q * (q - 1) * (q ^ (2 * (s - 1) - 1) - q ^ (s - 1 - 1)) =
      (q - 1) * (q ^ (2 * s - 2) - q ^ (s - 1)) := by
    rw [mul_assoc, show 2 * (s - 1) - 1 = 2 * s - 3 by omega]; exact hd_mul
  rw [hd_id, hn_id] at hdef_id
  let term : ℕ → ℕ := fun j ↦ (q * (q - 1) * ∑ i ∈ Finset.univ.filter
    (fun i : Fin 1 ↦ (![s - 1] : Fin 1 → ℕ) i ≤ j), q ^ ((![s - 1] : Fin 1 → ℕ) i - 1)) / q ^ j
  have hmem : s - 1 ∈ Finset.Ico 1 (2 * (s - 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hrest : ∑ j ∈ (Finset.Ico 1 (2 * (s - 1))).erase (s - 1), term j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hlt | hgt
      · have hflt : (Finset.univ.filter fun i : Fin 1 ↦ (![s - 1] : Fin 1 → ℕ) i ≤ j) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ ↦ by fin_cases i; simp; omega
        dsimp only [term]; rw [hflt]; simp
      · apply Nat.div_eq_of_lt
        have hflt : (Finset.univ.filter fun i : Fin 1 ↦ (![s - 1] : Fin 1 → ℕ) i ≤ j) =
            Finset.univ := Finset.filter_eq_self.mpr fun i _ ↦ by fin_cases i; simp; omega
        rw [hflt, Fin.sum_univ_one]; simp only [Matrix.cons_val_zero, show s - 1 - 1 = s - 2 by
          omega]
        rw [mul_right_comm, ← pow_succ', show s - 2 + 1 = s - 1 by omega]
        have hq_lt : (q - 1) * q ^ (s - 1) < q ^ s := by
          have hmul := Nat.mul_lt_mul_of_pos_right (by omega : q - 1 < q)
            (Nat.pow_pos hq_pos (n := s - 1))
          rwa [← pow_succ', Nat.sub_add_cancel (by omega)] at hmul
        rw [mul_comm]; exact hq_lt.trans_le (Nat.pow_le_pow_right hq_pos (by omega : s ≤ j))
  have hmid : term (s - 1) = q - 1 := by
    have hflt : (Finset.univ.filter fun i : Fin 1 ↦ (![s - 1] : Fin 1 → ℕ) i ≤ s - 1) =
        Finset.univ := Finset.filter_eq_self.mpr fun i _ ↦ by fin_cases i; simp
    dsimp only [term]; rw [hflt, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, show s - 1 - 1 = s - 2 by omega]
    rw [mul_right_comm, ← pow_succ', show s - 2 + 1 = s - 1 by omega,
      mul_comm (q ^ (s - 1)) (q - 1), Nat.mul_div_cancel _ (Nat.pow_pos hq_pos)]
  have hsum_id : ∑ j ∈ Finset.Ico 1 (2 * (s - 1)), term j = q - 1 := by
    rw [← Finset.add_sum_erase _ _ hmem, hmid, hrest, add_zero]
  change griesmerBound q (2 * (s - 1)) ((q - 1) * (q ^ (2 * s - 2) - q ^ (s - 1))) +
    ∑ j ∈ Finset.Ico 1 (2 * (s - 1)), term j = q ^ (2 * s - 1) - q ^ s at hdef_id
  rw [griesmerDefect_def, ← hdef_id, hsum_id, Nat.add_sub_cancel_left]

/-- **Repaired double-dimension family**: for `3 ≤ s`, `(2*s - 2, s)` gives a Griesmer-optimal
`[q^(2*s-2) - q^s, 2*(s-1), (q-1)*(q^(2*s-3) - q^(s-1))]_q` code; and when `Fintype.card F ≤ s`,
the `q`-copy repetition of `(2*s - 2, s - 1)` gives an optimal
`[q^(2*s-1) - q^s, 2*(s-1), (q-1)*(q^(2*s-2) - q^(s-1))]_q` code with Griesmer defect `q - 1`. -/
theorem section_two_double_dim_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s : ℕ} (hs : 3 ≤ s) :
    let q := Fintype.card F; let k := 2 * (s - 1)
    let n₁ := q ^ (2 * s - 2) - q ^ s; let d₁ := (q - 1) * (q ^ (2 * s - 3) - q ^ (s - 1))
    (∃ S : Fin 1 → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ Module.finrank F (S 0) = s ∧
        Fintype.card (SubspaceComplementCoord S) = n₁ ∧
        Module.finrank F (subspaceComplementCode S) = k ∧
        (subspaceComplementCode S : Set (SubspaceComplementCoord S → F)).hammingMinDist = d₁ ∧
        griesmerDefect q k d₁ n₁ = 0 ∧ IsOptimalCodeParams F n₁ k d₁) ∧
      (q ≤ s →
        let n₂ := q ^ (2 * s - 1) - q ^ s; let d₂ := (q - 1) * (q ^ (2 * s - 2) - q ^ (s - 1))
        HasLinearCodeParams F n₂ k d₂ ∧ griesmerDefect q k d₂ n₂ = q - 1 ∧
          IsOptimalCodeParams F n₂ k d₂) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; let q := Fintype.card F
  constructor
  · obtain ⟨S, hdisj, h0, hcard, hdimC, hmin, hdef, hopt, _⟩ :=
      double_dim_single_base (F := F) hs (by omega : 1 ≤ s) (by omega)
    exact ⟨S, hdisj, h0, hcard, hdimC, hmin, hdef, hopt⟩
  · intro hqs
    obtain ⟨_, _, _, _, _, _, _, _, hparams₀⟩ :=
      double_dim_single_base (F := F) hs (by omega : 1 ≤ s - 1) (by omega)
    have hrep := repeat_copies_params (r := q) (by omega) hparams₀
    have hn_mul : q * (q ^ (2 * s - 2) - q ^ (s - 1)) = q ^ (2 * s - 1) - q ^ s := by
      rw [Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ',
        show 2 * s - 2 + 1 = 2 * s - 1 by omega, show s - 1 + 1 = s by omega]
    have hd_mul : q * ((q - 1) * (q ^ (2 * s - 3) - q ^ (s - 1 - 1))) =
        (q - 1) * (q ^ (2 * s - 2) - q ^ (s - 1)) := by
      rw [mul_left_comm, Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ',
        show 2 * s - 3 + 1 = 2 * s - 2 by omega, show s - 1 - 1 + 1 = s - 1 by omega]
    change HasLinearCodeParams F (q * (q ^ (2 * s - 2) - q ^ (s - 1))) (2 * (s - 1))
      (q * ((q - 1) * (q ^ (2 * s - 3) - q ^ (s - 1 - 1)))) at hrep
    rw [hn_mul, hd_mul] at hrep
    have hdef_val := double_dim_rep_defect hq hs
    have hdvd : q ^ (q - 1) ∣ (q - 1) * (q ^ (2 * s - 2) - q ^ (s - 1)) :=
      dvd_mul_of_dvd_right (Nat.dvd_sub (pow_dvd_pow q (by omega)) (pow_dvd_pow q (by omega))) _
    exact ⟨hrep, hdef_val, isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (m := q)
      (by omega : 1 ≤ q) (by omega : q ≤ 2 * (s - 1)) hdvd hrep (by rw [hdef_val]; omega)⟩

end Examples

/-! ### Joint intended-domain non-vacuity witness -/

section Witness

/-- Joint intended-domain non-vacuity witness over `ZMod 3`: an explicit `iSupIndep` family of
three subspaces of dimensions `![2, 2, 4]` in `Fin 8 → ZMod 3` satisfies all hypotheses of both
`theorem_two_part3_repaired` and `corollary_two_repaired`, yielding an optimal `[6464, 8, 4308]_3`
code of Griesmer defect `1`. -/
theorem joint_witness_theorem_two_part3_corollary_two :
    ∃ S : Fin 3 → Submodule (ZMod 3) (Fin 8 → ZMod 3),
      let u := fun i : Fin 3 ↦ Module.finrank (ZMod 3) (S i)
      let n := Fintype.card (ZMod 3) ^ 8 - 1 - ∑ i : Fin 3, (Fintype.card (ZMod 3) ^ u i - 1)
      let d := (Fintype.card (ZMod 3) - 1) *
        (Fintype.card (ZMod 3) ^ (8 - 1) - ∑ i : Fin 3, Fintype.card (ZMod 3) ^ (u i - 1))
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ u = ![2, 2, 4] ∧ n = 6464 ∧ d = 4308 ∧
        HasLinearCodeParams (ZMod 3) n 8 d ∧ griesmerDefect (Fintype.card (ZMod 3)) 8 d n = 1 ∧
        IsOptimalCodeParams (ZMod 3) n 8 d ∧
        (subspaceComplementCode S :
          Set (SubspaceComplementCoord S → ZMod 3)).hammingMinDist = d := by
  let u₀ : Fin 3 → ℕ := ![2, 2, 4]
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 3) (k := 8) (u := u₀)
    (by decide)
  have hu : (fun i : Fin 3 ↦ Module.finrank (ZMod 3) (S i)) = u₀ := funext hSdim
  have hdim1 : ∀ i : Fin 3, 1 ≤ Module.finrank (ZMod 3) (S i) := fun i ↦ by
    rw [hSdim i]; fin_cases i <;> decide
  have hdim2 : ∀ i : Fin 3, 2 ≤ Module.finrank (ZMod 3) (S i) := fun i ↦ by
    rw [hSdim i]; fin_cases i <;> decide
  have hcond2 : ∑ i : Fin 3, (Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) (S i) - 1) <
      Fintype.card (ZMod 3) ^ 8 - Fintype.card (ZMod 3) ^ (8 - 1) := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_three]
  have hmono : Monotone (fun i : Fin 3 ↦ Module.finrank (ZMod 3) (S i)) := fun a b hab ↦ by
    change Module.finrank (ZMod 3) (S a) ≤ Module.finrank (ZMod 3) (S b)
    rw [hSdim a, hSdim b]; fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | (dsimp [u₀]; decide)
  have hmult : ∀ m : ℕ, (Finset.univ.filter fun i : Fin 3 ↦
      Module.finrank (ZMod 3) (S i) = m).card ≤ Fintype.card (ZMod 3) :=
    fun _ ↦ (Finset.card_filter_le _ _).trans (by rw [ZMod.card]; simp)
  have hgap : ∀ i j : Fin 3, Module.finrank (ZMod 3) (S i) < Module.finrank (ZMod 3) (S j) →
      Module.finrank (ZMod 3) (S i) + 2 ≤ Module.finrank (ZMod 3) (S j) := fun i j hij ↦ by
    rw [hSdim i, hSdim j] at hij ⊢; fin_cases i <;> fin_cases j <;> simp [u₀] at hij ⊢
  have huniq :
      3 - (Finset.univ.image (fun i : Fin 3 ↦ Module.finrank (ZMod 3) (S i))).card = 1 := by
    rw [hu]; decide
  have hth2 := theorem_two_part3_repaired (by decide : 1 ≤ 8) hiSup.pairwiseDisjoint hdim1 hcond2
    hmono hmult hgap
  have hcor2 := corollary_two_repaired (by decide : 1 ≤ 8) hiSup.pairwiseDisjoint hdim2 hcond2
    (by decide : 1 ≤ 3) huniq (fun i _ _ _ m hlt ↦ hgap i m hlt)
  have hn_val : Fintype.card (ZMod 3) ^ 8 - 1 -
      ∑ i : Fin 3, (Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) (S i) - 1) = 6464 := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_three]
  have hd_val : (Fintype.card (ZMod 3) - 1) * (Fintype.card (ZMod 3) ^ (8 - 1) -
      ∑ i : Fin 3, Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S i) - 1)) = 4308 := by
    simp_rw [hSdim]; rw [ZMod.card]; norm_num [u₀, Fin.sum_univ_three]
  have hdef_exact : griesmerDefect (Fintype.card (ZMod 3)) 8
      ((Fintype.card (ZMod 3) - 1) * (Fintype.card (ZMod 3) ^ (8 - 1) -
        ∑ i : Fin 3, Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) (S i) - 1)))
      (Fintype.card (ZMod 3) ^ 8 - 1 -
        ∑ i : Fin 3, (Fintype.card (ZMod 3) ^ Module.finrank (ZMod 3) (S i) - 1)) = 1 := by
    rw [hn_val, hd_val, ZMod.card, griesmerDefect_def, griesmerBound_def]
    norm_num [Finset.sum_range_succ]
  exact ⟨S, hiSup.pairwiseDisjoint, hu, hn_val, hd_val, hth2.2, hdef_exact, hcor2.2.1, hcor2.2.2⟩

end Witness

end Papers.arxiv_2406_10825
