module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_13340.PolyExpand

/-!
# Linear Separating-Line Bound from Island Partitions (Section 4)

Constructively formalizes the Edelsbrunner–Robison–Shen separating-line bound used in Section 4
(`main.tex:642-650`, `main.tex:672`): every island partition `P` of a colored point set `(S, col)`
with `|P| ≥ 3` induces a set of at most `3 * |P| - 6` separating lines avoiding `S`.

## Proof outline

1. **Initial polygonal separation**: enclose all `m = |P|` pairwise-disjoint compact convex hulls
   `K_0, ..., K_{m-1}` strictly inside an open square `(-M, M)^2`, and strictly separate every pair
   `K_i, K_j` by Hahn–Banach (`geometric_hahn_banach_compact_closed`) to obtain bounded convex
   polygons `P_i = polySet M (H i)` with `K_i ⊆ interior P_i` and pairwise-disjoint interiors.
2. **Elimination of unblocked non-box edges**: by outer induction on the number of unblocked active
   non-box half-planes (and inner induction on the number of other polygons intersecting the
   unconstrained interior), push an unblocked edge outward until either it vanishes, hits another
   polygon in its relative interior, or hits a polygon `P_j` at an endpoint `a`, in which case we
   insert the negated extreme bounding half-plane of `P_j` at `a` (permanently guarded against
   becoming unblocked and strictly shrinking the active obstacle set).
3. **Planar contact-graph bound**: once every active non-box edge of every `P_i` meets some `P_j`
   in its relative interior, the canonical lines of all active non-box half-planes map injectively
   to pairs `{i, j}` with pairwise-distinct contact points in `P_i ∩ P_j`, so
   `disjoint_interior_convex_contact_bound` yields at most `3 * m - 6` lines.
4. **Avoidance perturbation**: shift each separating line slightly within its strict separation
   margin to avoid all points of `S` while preserving strict separation of all heterochromatic
   pairs.

## Main results

* `Papers.arxiv_2402_13340.optLines_eq_zero_of_optPartition_le_one`: `Opt_P ≤ 1 → Opt_L = 0`.
* `Papers.arxiv_2402_13340.optLines_le_one_of_optPartition_eq_two`: `Opt_P = 2 → Opt_L ≤ 1`.
* `Papers.arxiv_2402_13340.exists_linesSeparate_of_islandPartition`: any island partition `P`
  with `3 ≤ P.card` induces `L` with `LinesSeparate S col L` and `L.card ≤ 3 * P.card - 6`.
* `Papers.arxiv_2402_13340.optLines_le_three_mul_optPartition_sub_six`:
  `3 ≤ optPartition S col → optLines S col ≤ 3 * optPartition S col - 6`.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Part 4: Constructive Elimination of All Unblocked Non-Box Edges -/

/-- A half-plane `h ∈ H i` is blocked if its relative interior meets some other
`polySet M (H j)`. -/
private def IsBlocked (M : ℝ) {m : ℕ} (H : Fin m → Finset HalfPlane2D) (i : Fin m)
    (h : HalfPlane2D) : Prop :=
  ∃ j : Fin m, j ≠ i ∧ (edgeRelint M (H i) h ∩ polySet M (H j)).Nonempty

/-- Guardedness invariant for newly inserted half-planes during the inner elimination loop:
either `edgeRelint` has already become empty, or `h` is anchored at an extreme endpoint `a`
(inside the current pushed polygon) with an immediate open-ray contact segment in some `P_j`. -/
private def IsGuarded [DecidableEq HalfPlane2D] (M : ℝ) {m : ℕ} (H : Fin m →
    Finset HalfPlane2D) (i : Fin m)
    (H_cur : Finset HalfPlane2D) (h₀ : HalfPlane2D) (c_cur : ℝ) (h : HalfPlane2D) : Prop :=
  edgeRelint M H_cur h = ∅ ∨
  ∃ j : Fin m, j ≠ i ∧ ∃ a w : Point,
    a ∈ polySet M H_cur ∧ h₀.a * a 0 + h₀.b * a 1 ≤ c_cur ∧
    h.eval a = 0 ∧ w ≠ 0 ∧ h.a * w 0 + h.b * w 1 = 0 ∧
    (∀ p ∈ polyEdge M H_cur h, ∃ r : ℝ, 0 ≤ r ∧ p = a + r • w) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) ε₀,
      a + r • w ∈ polyOpen M (H_cur.erase h) ∧ a + r • w ∈ polySet M (H j)

private lemma IsGuarded.insertHP [DecidableEq HalfPlane2D] {M : ℝ} {m : ℕ} {H : Fin m →
    Finset HalfPlane2D} {i : Fin m}
    {H_cur : Finset HalfPlane2D} {h₀ : HalfPlane2D} {c_cur c_next : ℝ} {h h_add : HalfPlane2D}
    (hg : IsGuarded M H i H_cur h₀ c_cur h) (hc : c_cur ≤ c_next)
    (hh_in : h ∈ H_cur) (hne_add : h_add ≠ h)
    (hne_open : (polyOpen M (insert h_add H_cur)).Nonempty)
    (hadd_le : ∀ p ∈ polySet M (insert (h₀.withC c_next) H_cur), h_add.eval p ≤ 0) :
    IsGuarded M H i (insert h_add H_cur) h₀ c_next h := by
  have hsub_set : polySet M (insert h_add H_cur) ⊆ polySet M H_cur :=
    polySet_anti (Finset.subset_insert _ _)
  rcases hg with hemp | ⟨j, hji, a, w, ha_set, ha_c, ha_h, hw_ne, hw_orth, hone, ε₀, hε₀, hray⟩
  · left
    ext p; simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    have hp' : p ∈ edgeRelint M H_cur h :=
      ⟨⟨hsub_set hp.1.1, hp.1.2⟩, hp.2.choose, hp.2.choose_spec.1,
        fun t ht ↦ hsub_set (hp.2.choose_spec.2 t ht)⟩
    rw [hemp] at hp'; exact hp'
  · have ha_pushed : a ∈ polySet M (insert (h₀.withC c_next) H_cur) := by
      intro g hg
      rcases mem_allHPs_iff.mp hg with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp only [HalfPlane2D.eval_eq, HalfPlane2D.withC_a, HalfPlane2D.withC_b,
            HalfPlane2D.withC_c]; linarith
        · exact ha_set g (mem_allHPs_of_mem h1')
      · exact ha_set g (mem_allHPs_of_box h2)
    have ha_add_le : h_add.eval a ≤ 0 := hadd_le a ha_pushed
    let d := h_add.a * w 0 + h_add.b * w 1
    rcases lt_or_eq_of_le ha_add_le with ha_lt | ha_eq
    · right
      let ε₁ := min ε₀ ((-h_add.eval a) / (|d| + 1))
      have hε₁ : 0 < ε₁ := lt_min hε₀ (div_pos (by linarith) (by positivity))
      refine ⟨j, hji, a, w, ?_, le_trans ha_c hc, ha_h, hw_ne, hw_orth,
        fun p hp ↦ hone p ⟨hsub_set hp.1, hp.2⟩, ε₁, hε₁, fun r hr ↦ ?_⟩
      · intro g hg
        rcases mem_allHPs_iff.mp hg with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact ha_lt.le
          · exact ha_set g (mem_allHPs_of_mem h1')
        · exact ha_set g (mem_allHPs_of_box h2)
      · have hr₀ : r ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        refine ⟨?_, (hray r hr₀).2⟩
        intro g hg
        rcases mem_allHPs_iff.mp hg with h1 | h2
        · obtain ⟨hgh, h1'⟩ := Finset.mem_erase.mp h1
          rcases Finset.mem_insert.mp h1' with hg_eq | h1''
          · rw [hg_eq, h_add.eval_add_smul]
            have hle1 : r < (-h_add.eval a) / (|d| + 1) :=
              lt_of_lt_of_le hr.2 (min_le_right _ _)
            have hmul : r * (|d| + 1) < -h_add.eval a :=
              (lt_div_iff₀ (by positivity)).mp hle1
            have hd_le : d ≤ |d| := le_abs_self d
            nlinarith [hr.1]
          · exact (hray r hr₀).1 g (mem_allHPs_of_mem (Finset.mem_erase.mpr ⟨hgh, h1''⟩))
        · exact (hray r hr₀).1 g (mem_allHPs_of_box h2)
    · rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
      · right
        refine ⟨j, hji, a, w, ?_, le_trans ha_c hc, ha_h, hw_ne, hw_orth,
          fun p hp ↦ hone p ⟨hsub_set hp.1, hp.2⟩, ε₀, hε₀, fun r hr ↦ ?_⟩
        · intro g hg
          rcases mem_allHPs_iff.mp hg with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact ha_eq.le
            · exact ha_set g (mem_allHPs_of_mem h1')
          · exact ha_set g (mem_allHPs_of_box h2)
        · refine ⟨?_, (hray r hr).2⟩
          intro g hg
          rcases mem_allHPs_iff.mp hg with h1 | h2
          · obtain ⟨hgh, h1'⟩ := Finset.mem_erase.mp h1
            rcases Finset.mem_insert.mp h1' with hg_eq | h1''
            · rw [hg_eq, h_add.eval_add_smul, ha_eq, zero_add]; nlinarith [hr.1]
            · exact (hray r hr).1 g (mem_allHPs_of_mem (Finset.mem_erase.mpr ⟨hgh, h1''⟩))
          · exact (hray r hr).1 g (mem_allHPs_of_box h2)
      · -- `h_add.eval a = 0` and `d = 0`: impossible since `h_add ≠ h` and `polyOpen` is nonempty!
        exfalso
        have hdet : h.a * h_add.b - h.b * h_add.a = 0 := by
          by_cases hw0 : w 0 ≠ 0
          · have : (h.a * h_add.b - h.b * h_add.a) * w 0 = 0 := by
              linear_combination h_add.b * hw_orth - h.b * hd_zero
            exact (mul_eq_zero.mp this).resolve_right hw0
          · push Not at hw0
            have hw1 : w 1 ≠ 0 := fun h1 ↦ hw_ne (by
              ext c; fin_cases c
              · change w 0 = 0; exact hw0
              · change w 1 = 0; exact h1)
            have : (h.a * h_add.b - h.b * h_add.a) * w 1 = 0 := by
              linear_combination -h_add.a * hw_orth + h.a * hd_zero
            exact (mul_eq_zero.mp this).resolve_right hw1
        rcases HalfPlane2D.eq_or_eq_neg_of_det_zero hdet ha_h ha_eq with h1 | h2
        · exact hne_add h1.symm
        · obtain ⟨O, hO⟩ := hne_open
          have hO1 : h.eval O < 0 :=
            hO h (mem_allHPs_of_mem (Finset.mem_insert_of_mem hh_in))
          have hO2 : h_add.eval O < 0 :=
            hO h_add (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
          rw [h2, HalfPlane2D.eval_neg] at hO1
          linarith
      · -- `h_add.eval a = 0`, `d > 0`: cuts off the entire open ray `r > 0`, so `edgeRelint = ∅`!
        left
        ext p; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hp_set, hp_h⟩, ε, hε, hseg⟩
        have h1 : p + (ε / 2) • h.tangent ∈ polyEdge M (insert h_add H_cur) h :=
          ⟨hseg (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith),
            by rw [h.eval_add_tangent, hp_h]⟩
        have h2 : p + (-(ε / 2)) • h.tangent ∈ polyEdge M (insert h_add H_cur) h :=
          ⟨hseg (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith),
            by rw [h.eval_add_tangent, hp_h]⟩
        have honly_a : ∀ q ∈ polyEdge M (insert h_add H_cur) h, q = a := by
          intro q hq
          obtain ⟨r, hr0, rfl⟩ := hone q ⟨hsub_set hq.1, hq.2⟩
          have hle := hq.1 h_add (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
          rw [h_add.eval_add_smul, ha_eq, zero_add] at hle
          have hr_eq : r = 0 := by nlinarith
          simp [hr_eq]
        have heq1 := honly_a _ h1
        have heq2 := honly_a _ h2
        have htan_zero : ε • h.tangent = 0 := by
          have : (p + (ε / 2) • h.tangent) - (p + (-(ε / 2)) • h.tangent) = ε • h.tangent := by
            ext c; fin_cases c <;> (simp; ring)
          rw [← this, heq1, heq2, sub_self]
        have hnorm0 : ‖ε • h.tangent‖ = 0 := by rw [htan_zero, norm_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, h.norm_tangent, mul_one] at hnorm0
        linarith

private lemma IsGuarded.blocked_of_relint_nonempty [DecidableEq HalfPlane2D] {M : ℝ} {m : ℕ}
    {H : Fin m → Finset HalfPlane2D} {i : Fin m} {H_final : Finset HalfPlane2D}
    {h₀ : HalfPlane2D} {c_final : ℝ} {h : HalfPlane2D}
    (hg : IsGuarded M H i H_final h₀ c_final h)
    (hrel : (edgeRelint M H_final h).Nonempty)
    (_hnonbox : h ∉ boxHPs M) :
    ∃ j : Fin m, j ≠ i ∧ (edgeRelint M H_final h ∩ polySet M (H j)).Nonempty := by
  rcases hg with hemp | ⟨j, hji, a, w, _, _, ha_h, _, hw_orth, _, ε₀, hε₀, hray⟩
  · rw [hemp] at hrel; exact absurd hrel Set.not_nonempty_empty
  · let p := a + (ε₀ / 2) • w
    have hr : ε₀ / 2 ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by linarith, by linarith⟩
    obtain ⟨hp_open, hp_Pj⟩ := hray (ε₀ / 2) hr
    have hph : h.eval p = 0 := by rw [h.eval_add_smul, ha_h, hw_orth]; ring
    have hp_oth : ∀ g ∈ allHPs M H_final, g ≠ h → g.eval p < 0 := by
      intro g hg hgh
      apply hp_open
      rcases mem_allHPs_iff.mp hg with h1 | h2
      · exact mem_allHPs_of_mem (Finset.mem_erase.mpr ⟨hgh, h1⟩)
      · exact mem_allHPs_of_box h2
    have hp_set : p ∈ polySet M H_final := fun g hg ↦ by
      by_cases hgh : g = h
      · rw [hgh, hph]
      · exact (hp_oth g hg hgh).le
    have hp_rel : p ∈ edgeRelint M H_final h := mem_edgeRelint_of_other_lt ⟨hp_set, hph⟩ hp_oth
    exact ⟨j, hji, p, hp_rel, hp_Pj⟩

/-- Case B step of `inner_eliminate_edge`: given an unblocked active pushed edge `hStar`, produce a
new non-box half-plane `h_new ∉ H_cur` that is guarded, contains `polySet M (insert hStar H_cur)`,
keeps `polyOpen` nonempty, and eliminates an active blocking polygon `j₁ ≠ i`. -/
private lemma inner_step_caseB [DecidableEq HalfPlane2D] {M : ℝ} (hM : 0 ≤ M) {m : ℕ}
    {H : Fin m → Finset HalfPlane2D} {i : Fin m} {H_cur : Finset HalfPlane2D}
    {h₀ : HalfPlane2D} {cStar : ℝ}
    (hopen_star_ne : (polyOpen M (insert (h₀.withC cStar) H_cur)).Nonempty)
    (hdisj_star : ∀ j : Fin m, j ≠ i →
      Disjoint (polyOpen M (insert (h₀.withC cStar) H_cur)) (polyOpen M (H j)))
    (hrel_ne : (edgeRelint M (insert (h₀.withC cStar) H_cur) (h₀.withC cStar)).Nonempty)
    (hrel_unblk : ∀ j : Fin m, j ≠ i →
      edgeRelint M (insert (h₀.withC cStar) H_cur) (h₀.withC cStar) ∩ polySet M (H j) = ∅)
    (hstep_ex : ∀ n : ℕ, ∃ j : Fin m, j ≠ i ∧
      ∃ z : Point, z ∈ polyOpen M (insert (h₀.withC (cStar + 1 / ((n : ℝ) + 1))) H_cur) ∧
        z ∈ polyOpen M (H j)) :
    ∃ (h_new : HalfPlane2D) (j₁ : Fin m),
      j₁ ≠ i ∧ (polyOpen M H_cur ∩ polyOpen M (H j₁)).Nonempty ∧
      h_new ∉ boxHPs M ∧ h_new ∉ H_cur ∧
      (∀ p ∈ polySet M (insert (h₀.withC cStar) H_cur), h_new.eval p ≤ 0) ∧
      (polyOpen M (insert h_new H_cur)).Nonempty ∧
      IsGuarded M H i (insert h_new H_cur) h₀ cStar h_new ∧
      Disjoint (polyOpen M (insert h_new H_cur)) (polyOpen M (H j₁)) := by
  classical
  let hStar := h₀.withC cStar
  choose jn hjn_ne zn hzn_cur hzn_j using hstep_ex
  obtain ⟨j₁, hj₁_inf⟩ := Finite.exists_infinite_fiber jn
  have hj₁_inf' : Set.Infinite {n : ℕ | jn n = j₁} := Set.infinite_coe_iff.mp hj₁_inf
  let subIdx : ℕ → ℕ := Nat.nth (fun n ↦ jn n = j₁)
  have hsub_mono : StrictMono subIdx := Nat.nth_strictMono hj₁_inf'
  have hsub_eq : ∀ k : ℕ, jn (subIdx k) = j₁ := fun k ↦ Nat.nth_mem_of_infinite hj₁_inf' k
  have hj₁_ne : j₁ ≠ i := hsub_eq 0 ▸ hjn_ne (subIdx 0)
  have hzk_cur : ∀ k : ℕ, zn (subIdx k) ∈ polyOpen M H_cur := fun k ↦
    polyOpen_anti (Finset.subset_insert _ _) (hzn_cur (subIdx k))
  have hzk_j₁ : ∀ k : ℕ, zn (subIdx k) ∈ polyOpen M (H j₁) := fun k ↦
    hsub_eq k ▸ hzn_j (subIdx k)
  have hzk_eval_pos : ∀ k : ℕ, 0 < hStar.eval (zn (subIdx k)) := fun k ↦ by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hz_star : zn (subIdx k) ∈ polyOpen M (insert hStar H_cur) := by
        intro g hg
        rcases mem_allHPs_iff.mp hg with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hlt
          · exact hzk_cur k g (mem_allHPs_of_mem h1')
        · exact hzk_cur k g (mem_allHPs_of_box h2)
      exact Set.disjoint_left.mp (hdisj_star j₁ hj₁_ne) hz_star (hzk_j₁ k)
    · have hz_set : zn (subIdx k) ∈ polySet M (insert hStar H_cur) := by
        intro g hg
        rcases mem_allHPs_iff.mp hg with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact heq.le
          · exact (hzk_cur k g (mem_allHPs_of_mem h1')).le
        · exact (hzk_cur k g (mem_allHPs_of_box h2)).le
      exact Set.disjoint_left.mp
        (polyOpen_inter_polySet_empty_of_disjoint hopen_star_ne (hdisj_star j₁ hj₁_ne))
        hz_set (hzk_j₁ k)
  have hzk_eval_lt : ∀ k : ℕ, hStar.eval (zn (subIdx k)) < 1 / ((subIdx k : ℝ) + 1) :=
    fun k ↦ by
    have h1 := hzn_cur (subIdx k) (h₀.withC (cStar + 1 / ((subIdx k : ℝ) + 1)))
      (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
    simp only [hStar, HalfPlane2D.eval_eq, HalfPlane2D.withC_a, HalfPlane2D.withC_b,
      HalfPlane2D.withC_c] at h1 ⊢; linarith
  -- Extract a limit point `a ∈ polyEdge M (insert hStar H_cur) hStar ∩ polySet M (H j₁)`!
  obtain ⟨a, ha_cur, φ, hφ_mono, hφ_tend⟩ := (isCompact_polySet hM H_cur).tendsto_subseq
    (fun k ↦ polyOpen_subset_polySet M H_cur (hzk_cur k))
  have ha_Pj₁ : a ∈ polySet M (H j₁) := (isClosed_polySet M (H j₁)).mem_of_tendsto hφ_tend
    (Filter.Eventually.of_forall fun k ↦ polyOpen_subset_polySet M (H j₁) (hzk_j₁ (φ k)))
  have ha_hStar : hStar.eval a = 0 := by
    have ht1 : Filter.Tendsto (fun k ↦ hStar.eval (zn (subIdx (φ k)))) Filter.atTop
        (nhds (hStar.eval a)) := hStar.continuous_eval.continuousAt.tendsto.comp hφ_tend
    have ht0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((subIdx (φ k) : ℝ) + 1)) Filter.atTop
        (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (hsub_mono.comp hφ_mono).tendsto_atTop
    have hge0 : 0 ≤ hStar.eval a :=
      ge_of_tendsto' ht1 fun k ↦ (hzk_eval_pos (φ k)).le
    have hle0 : hStar.eval a ≤ 0 :=
      le_of_tendsto_of_tendsto' ht1 ht0 fun k ↦ (hzk_eval_lt (φ k)).le
    linarith
  -- Locate `a` at an endpoint of `[s_min, s_max]` and set unified tangent direction `t`!
  obtain ⟨s_min, s_max, hs_lt, hE_iff, hrel_iff⟩ :=
    edgeParam_interval_of_relint_nonempty hrel_ne
  have ha_star : a ∈ polySet M (insert hStar H_cur) := by
    intro g hg
    rcases mem_allHPs_iff.mp hg with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact ha_hStar.le
      · exact ha_cur g (mem_allHPs_of_mem h1')
    · exact ha_cur g (mem_allHPs_of_box h2)
  have ha_s_Icc : sParam hStar a ∈ Set.Icc s_min s_max :=
    (hE_iff _).mp (by rwa [linePt_sParam_eq hStar ha_hStar])
  have ha_not_Ioo : sParam hStar a ∉ Set.Ioo s_min s_max := fun hIoo ↦
    Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr (hrel_unblk j₁ hj₁_ne))
      ((hrel_iff a).mpr ⟨ha_hStar, hIoo⟩) ha_Pj₁
  have ha_end : sParam hStar a = s_min ∨ sParam hStar a = s_max := by
    rcases eq_or_lt_of_le ha_s_Icc.1 with h1 | h1
    · exact Or.inl h1.symm
    · rcases eq_or_lt_of_le ha_s_Icc.2 with h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ ha_not_Ioo
  let σ : ℝ := if sParam hStar a = s_min then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  let tVec : Point := σ • hStar.tangent
  let L_edge : ℝ := s_max - s_min
  have hL_pos : 0 < L_edge := by dsimp only [L_edge]; linarith
  have hseg_rel : ∀ r ∈ Set.Ioo (0 : ℝ) L_edge,
      a + r • tVec ∈ edgeRelint M (insert hStar H_cur) hStar := by
    intro r hr
    have hrew : a + r • tVec = a + (r * σ) • hStar.tangent := by
      simp only [tVec, smul_smul]
    rw [hrel_iff, hrew, hStar.eval_add_tangent, ha_hStar, sParam_add_tangent]
    refine ⟨rfl, ?_⟩
    dsimp only [σ, L_edge] at hr ⊢
    rcases ha_end with h1 | h2
    · simp only [h1, ↓reduceIte, mul_one]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · have hσ_neg : (if sParam hStar a = s_min then (1 : ℝ) else -1) = -1 := by
        split_ifs with h
        · linarith
        · rfl
      rw [hσ_neg, h2]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hb_mem : a + L_edge • tVec ∈ polySet M (insert hStar H_cur) := by
    have hrew : a + L_edge • tVec = a + (L_edge * σ) • hStar.tangent := by
      simp only [tVec, smul_smul]
    rw [hrew, ← linePt_sParam_eq hStar ha_hStar, ← linePt_add, hE_iff]
    dsimp only [σ, L_edge]
    rcases ha_end with h1 | h2
    · simp only [h1, ↓reduceIte, mul_one]; exact ⟨by linarith, by linarith⟩
    · have hσ_neg : (if sParam hStar a = s_min then (1 : ℝ) else -1) = -1 := by
        split_ifs with h
        · linarith
        · rfl
      rw [hσ_neg, h2]; exact ⟨by linarith, by linarith⟩
  have hneg_out : ∀ r : ℝ, r < 0 → a + r • tVec ∉ polySet M H_cur := by
    intro r hr hmem
    have hrew : a + r • tVec = a + (r * σ) • hStar.tangent := by
      simp only [tVec, smul_smul]
    have hmem_star : a + (r * σ) • hStar.tangent ∈ polySet M (insert hStar H_cur) := by
      intro g hg
      rcases mem_allHPs_iff.mp hg with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · rw [hStar.eval_add_tangent, ha_hStar]
        · exact (hrew ▸ hmem) g (mem_allHPs_of_mem h1')
      · exact (hrew ▸ hmem) g (mem_allHPs_of_box h2)
    rw [← linePt_sParam_eq hStar ha_hStar, ← linePt_add, hE_iff] at hmem_star
    dsimp only [σ] at hmem_star
    rcases ha_end with h1 | h2
    · simp only [h1, ↓reduceIte, mul_one] at hmem_star; linarith [hmem_star.1]
    · have hσ_neg : (if sParam hStar a = s_min then (1 : ℝ) else -1) = -1 := by
        split_ifs with h
        · linarith
        · rfl
      rw [hσ_neg, h2] at hmem_star; linarith [hmem_star.2]
  -- Orthonormal coordinates `(xC p, yC p)` at `a`: `p = a + xC p • tVec + yC p •
  -- hStar.normal`!
  let xC (p : Point) : ℝ := σ * (sParam hStar p - sParam hStar a)
  let yC (p : Point) : ℝ := hStar.eval p
  have hcoord : ∀ p : Point, p = a + xC p • tVec + yC p • hStar.normal := fun p ↦ by
    have ha_c : hStar.a * a 0 + hStar.b * a 1 = hStar.c := by
      simp only [HalfPlane2D.eval_eq] at ha_hStar; linarith
    ext c; fin_cases c
    · change p 0 =
      a 0 + (σ * ((-hStar.b * p 0 + hStar.a * p 1) - (-hStar.b * a 0 + hStar.a * a 1))) *
          (σ * (-hStar.b)) + (hStar.a * p 0 + hStar.b * p 1 - hStar.c) * hStar.a
      rw [← ha_c]
      have hsq : σ * ((-hStar.b * p 0 + hStar.a * p 1) - (-hStar.b * a 0 + hStar.a * a 1)) *
          (σ * (-hStar.b)) =
          σ ^ 2 * (((-hStar.b * p 0 + hStar.a * p 1) - (-hStar.b * a 0 + hStar.a * a 1)) *
            (-hStar.b)) := by ring
      rw [hsq, hσ_sq, one_mul]
      linear_combination -(p 0 - a 0) * hStar.norm_sq
    · change p 1 =
      a 1 + (σ * ((-hStar.b * p 0 + hStar.a * p 1) - (-hStar.b * a 0 + hStar.a * a 1))) *
          (σ * hStar.a) + (hStar.a * p 0 + hStar.b * p 1 - hStar.c) * hStar.b
      rw [← ha_c]
      have hsq : σ * ((-hStar.b * p 0 + hStar.a * p 1) - (-hStar.b * a 0 + hStar.a * a 1)) *
          (σ * hStar.a) =
          σ ^ 2 * (((-hStar.b * p 0 + hStar.a * p 1) - (-hStar.b * a 0 + hStar.a * a 1)) *
            hStar.a) := by ring
      rw [hsq, hσ_sq, one_mul]
      linear_combination -(p 1 - a 1) * hStar.norm_sq
  have hdot_eval : ∀ (g : HalfPlane2D) (p : Point),
      g.eval p = g.eval a + (g.a * tVec 0 + g.b * tVec 1) * xC p +
        (g.a * hStar.normal 0 + g.b * hStar.normal 1) * yC p := fun g p ↦ by
    conv_lhs => rw [hcoord p]
    rw [g.eval_add_smul, g.eval_add_smul]; ring
  -- Step B1: Find left-bounding constraint `e_L ∈ allHPs M H_cur` at `a` with `α_L < 0`!
  have hex_eL : ∃ eL ∈ allHPs M H_cur, eL.eval a = 0 ∧
    eL.a * tVec 0 + eL.b * tVec 1 < 0 := by
    let negs := (allHPs M H_cur).filter fun g ↦ g.eval a < 0
    let δ₁ : ℝ := if hne' : negs.Nonempty then
      (negs.image fun g ↦ -g.eval a).min' (hne'.image _) / 2 else 1
    have hδ₁ : 0 < δ₁ := by
      dsimp only [δ₁]; split_ifs with hne'
      · have hm := Finset.min'_mem (negs.image fun g ↦ -g.eval a) (hne'.image _)
        rcases Finset.mem_image.mp hm with ⟨g, hg, hge⟩
        have hlt := (Finset.mem_filter.mp hg).2
        linarith
      · norm_num
    have hout : a + (-δ₁) • tVec ∉ polySet M H_cur := hneg_out (-δ₁) (by linarith)
    simp only [mem_polySet_iff, not_forall, not_le] at hout
    obtain ⟨eL, heL_in, heL_pos⟩ := hout
    have heL_0 : eL.eval a = 0 := by
      refine le_antisymm (ha_cur eL heL_in) ?_
      by_contra hneg; push Not at hneg
      have heL_neg : eL ∈ negs := Finset.mem_filter.mpr ⟨heL_in, hneg⟩
      have hne' : negs.Nonempty := ⟨eL, heL_neg⟩
      have hmin_le : (negs.image fun g ↦ -g.eval a).min' (hne'.image _) ≤ -eL.eval a :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨eL, heL_neg, rfl⟩)
      have hδ_le : δ₁ ≤ (-eL.eval a) / 2 := by
        simp only [δ₁, hne', ↓reduceDIte]; linarith
      have hdist : dist (a + (-δ₁) • tVec) a = δ₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos hδ₁, show ‖tVec‖ = 1 by
            simp only [tVec, norm_smul, Real.norm_eq_abs, hStar.norm_tangent, mul_one]
            nlinarith [sq_abs σ, hσ_sq, abs_nonneg σ], mul_one]
      have hlip := eL.abs_eval_sub_le (a + (-δ₁) • tVec) a
      rw [hdist, abs_le] at hlip
      linarith
    rw [eL.eval_add_smul, heL_0, zero_add] at heL_pos
    exact ⟨eL, heL_in, heL_0, by nlinarith⟩
  obtain ⟨eL, heL_in, heL_0, hαL_neg⟩ := hex_eL
  let αL := eL.a * tVec 0 + eL.b * tVec 1
  let βL := eL.a * hStar.normal 0 + eL.b * hStar.normal 1
  let mL := -βL / αL
  have hQ_ge_mL : ∀ p ∈ polySet M H_cur, mL * yC p ≤ xC p := fun p hp ↦ by
    have hle := hp eL heL_in
    rw [hdot_eval eL p, heL_0, zero_add] at hle
    have hmul : αL * mL = -βL := by
      dsimp only [mL]; exact mul_div_cancel₀ _ (show αL ≠ 0 from hαL_neg.ne)
    change αL * xC p + βL * yC p ≤ 0 at hle
    have hfac : αL * (xC p - mL * yC p) = αL * xC p + βL * yC p := by
      linear_combination -yC p * hmul
    nlinarith only [hle, hfac, show αL < 0 from hαL_neg]
  have hQopen_gt_mL : ∀ p ∈ polyOpen M H_cur, mL * yC p < xC p := fun p hp ↦ by
    have hlt := hp eL heL_in
    rw [hdot_eval eL p, heL_0, zero_add] at hlt
    have hmul : αL * mL = -βL := by
      dsimp only [mL]; exact mul_div_cancel₀ _ (show αL ≠ 0 from hαL_neg.ne)
    change αL * xC p + βL * yC p < 0 at hlt
    have hfac : αL * (xC p - mL * yC p) = αL * xC p + βL * yC p := by
      linear_combination -yC p * hmul
    nlinarith only [hlt, hfac, show αL < 0 from hαL_neg]
  -- Step B2: Find `gStar ∈ H j₁` minimizing `m(g) = -β_g / α_g` among `g.eval a = 0, α_g >
  -- 0`!
  let αOf (g : HalfPlane2D) : ℝ := g.a * tVec 0 + g.b * tVec 1
  let βOf (g : HalfPlane2D) : ℝ := g.a * hStar.normal 0 + g.b * hStar.normal 1
  let mOf (g : HalfPlane2D) : ℝ := -βOf g / αOf g
  let Gpos : Finset HalfPlane2D := (H j₁).filter fun g ↦ g.eval a = 0 ∧ 0 < αOf g
  have hGpos_ne : Gpos.Nonempty := by
    let negs := (allHPs M (H j₁)).filter fun g ↦ g.eval a < 0
    let δ₂ : ℝ := min (L_edge / 2) (if hne' : negs.Nonempty then
      (negs.image fun g ↦ -g.eval a).min' (hne'.image _) / 2 else 1)
    have hδ₂ : 0 < δ₂ := lt_min (by linarith) (by
      split_ifs with hne'
      · have hm := Finset.min'_mem (negs.image fun g ↦ -g.eval a) (hne'.image _)
        rcases Finset.mem_image.mp hm with ⟨g, hg, hge⟩
        linarith [(Finset.mem_filter.mp hg).2]
      · norm_num)
    have hpδ_rel : a + δ₂ • tVec ∈ edgeRelint M (insert hStar H_cur) hStar :=
      hseg_rel δ₂ ⟨hδ₂, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hpδ_not : a + δ₂ • tVec ∉ polySet M (H j₁) := fun hmem ↦
      Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr (hrel_unblk j₁ hj₁_ne))
        hpδ_rel hmem
    have hpδ_box : ∀ g ∈ boxHPs M, g.eval (a + δ₂ • tVec) ≤ 0 := fun g hg ↦
      hpδ_rel.1.1 g (mem_allHPs_of_box hg)
    simp only [mem_polySet_iff, mem_allHPs_iff, not_forall, not_le] at hpδ_not
    obtain ⟨g, hg_u, hg_pos⟩ := hpδ_not
    have hg_in : g ∈ H j₁ := by
      rcases hg_u with h1 | h2
      · exact h1
      · exact absurd (hpδ_box g h2) (not_le.mpr hg_pos)
    have hg_0 : g.eval a = 0 := by
      refine le_antisymm (ha_Pj₁ g (mem_allHPs_of_mem hg_in)) ?_
      by_contra hneg; push Not at hneg
      have hg_neg : g ∈ negs :=
        Finset.mem_filter.mpr ⟨mem_allHPs_of_mem hg_in, hneg⟩
      have hne' : negs.Nonempty := ⟨g, hg_neg⟩
      have hmin_le : (negs.image fun g' ↦ -g'.eval a).min' (hne'.image _) ≤ -g.eval a :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨g, hg_neg, rfl⟩)
      have hδ_le : δ₂ ≤ (-g.eval a) / 2 :=
        (min_le_right _ _).trans (by simp only [hne', ↓reduceDIte]; linarith)
      have hdist : dist (a + δ₂ • tVec) a = δ₂ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ₂,
          show ‖tVec‖ = 1 by
            simp only [tVec, norm_smul, Real.norm_eq_abs, hStar.norm_tangent, mul_one]
            nlinarith [sq_abs σ, hσ_sq, abs_nonneg σ], mul_one]
      have hlip := g.abs_eval_sub_le (a + δ₂ • tVec) a
      rw [hdist, abs_le] at hlip
      linarith
    rw [g.eval_add_smul, hg_0, zero_add] at hg_pos
    exact ⟨g, Finset.mem_filter.mpr ⟨hg_in, hg_0, by nlinarith⟩⟩
  obtain ⟨gStar, hgStar_mem, hgStar_min⟩ := Finset.exists_min_image Gpos mOf hGpos_ne
  obtain ⟨hgStar_Hj, hgStar_0, hαStar_pos⟩ := Finset.mem_filter.mp hgStar_mem
  let mStar := mOf gStar
  let h_new := gStar.neg
  -- Pick witness `q₀ = zn (subIdx 0) ∈ polyOpen M H_cur ∩ polyOpen M (H j₁)` with `yC q₀ >
  -- 0`!
  let q₀ := zn (subIdx 0)
  have hq₀_cur : q₀ ∈ polyOpen M H_cur := hzk_cur 0
  have hq₀_j₁ : q₀ ∈ polyOpen M (H j₁) := hzk_j₁ 0
  have hq₀_y : 0 < yC q₀ := hzk_eval_pos 0
  have hmL_lt : mL < mStar := by
    have h1 : mL * yC q₀ < xC q₀ := hQopen_gt_mL q₀ hq₀_cur
    have h2 : gStar.eval q₀ < 0 := hq₀_j₁ gStar (mem_allHPs_of_mem hgStar_Hj)
    rw [hdot_eval gStar q₀, hgStar_0, zero_add] at h2
    change αOf gStar * xC q₀ + βOf gStar * yC q₀ < 0 at h2
    have hmul : αOf gStar * mStar = -βOf gStar := by
      dsimp only [mStar, mOf]; exact mul_div_cancel₀ _ hαStar_pos.ne'
    have hfac : αOf gStar * (xC q₀ - mStar * yC q₀) = αOf gStar * xC q₀ + βOf gStar * yC q₀ := by
      linear_combination -yC q₀ * hmul
    have h3 : xC q₀ < mStar * yC q₀ := by nlinarith only [h2, hfac, hαStar_pos]
    nlinarith only [h1, h3, hq₀_y]
  -- Step B3: Verify all properties of `h_new = gStar.neg`!
  have hhnew_not_box : h_new ∉ boxHPs M := by
    intro hbox
    have hq₀_le : h_new.eval q₀ ≤ 0 :=
      (polyOpen_subset_polySet M H_cur hq₀_cur) h_new (mem_allHPs_of_box hbox)
    have hq₀_pos : 0 < h_new.eval q₀ := by
      rw [HalfPlane2D.eval_neg]; linarith [hq₀_j₁ gStar (mem_allHPs_of_mem hgStar_Hj)]
    linarith
  have hhnew_not_cur : h_new ∉ H_cur := by
    intro hmem
    have hq₀_neg := hq₀_cur h_new (mem_allHPs_of_mem hmem)
    have hq₀_pos : 0 < h_new.eval q₀ := by
      rw [HalfPlane2D.eval_neg]; linarith [hq₀_j₁ gStar (mem_allHPs_of_mem hgStar_Hj)]
    linarith
  have hhnew_contains_star : ∀ p ∈ polySet M (insert hStar H_cur), h_new.eval p ≤ 0 := by
    intro p hp
    have hp_cur : p ∈ polySet M H_cur := polySet_anti (Finset.subset_insert _ _) hp
    have hp_y : yC p ≤ 0 := hp hStar (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
    have hp_x : mL * yC p ≤ xC p := hQ_ge_mL p hp_cur
    have hmul : αOf gStar * mStar = -βOf gStar := by
      dsimp only [mStar, mOf]; exact mul_div_cancel₀ _ hαStar_pos.ne'
    rw [HalfPlane2D.eval_neg, hdot_eval gStar p, hgStar_0, zero_add]
    change -(αOf gStar * xC p + βOf gStar * yC p) ≤ 0
    have hfac : αOf gStar * (xC p - mStar * yC p) = αOf gStar * xC p + βOf gStar * yC p := by
      linear_combination -yC p * hmul
    have hdiff : mStar * yC p ≤ mL * yC p := mul_le_mul_of_nonpos_right hmL_lt.le hp_y
    nlinarith only [hfac, hp_x, hdiff, hαStar_pos]
  have hopen_next_ne : (polyOpen M (insert h_new H_cur)).Nonempty := by
    obtain ⟨O, hO⟩ := hopen_star_ne
    refine ⟨O, ?_⟩
    have hO_set : O ∈ polySet M (insert hStar H_cur) := polyOpen_subset_polySet _ _ hO
    have hO_y : yC O < 0 := hO hStar (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
    have hO_x : mL * yC O < xC O :=
      hQopen_gt_mL O (polyOpen_anti (Finset.subset_insert _ _) hO)
    have hmul : αOf gStar * mStar = -βOf gStar := by
      dsimp only [mStar, mOf]; exact mul_div_cancel₀ _ hαStar_pos.ne'
    intro g hg
    rcases mem_allHPs_iff.mp hg with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · rw [HalfPlane2D.eval_neg, hdot_eval gStar O, hgStar_0, zero_add]
        change -(αOf gStar * xC O + βOf gStar * yC O) < 0
        have hfac : αOf gStar * (xC O - mStar * yC O) = αOf gStar * xC O + βOf gStar * yC O := by
          linear_combination -yC O * hmul
        have hdiff : mStar * yC O < mL * yC O := mul_lt_mul_of_neg_right hmL_lt hO_y
        nlinarith only [hfac, hO_x, hdiff, hαStar_pos]
      · exact hO g (mem_allHPs_of_mem (Finset.mem_insert_of_mem h1'))
    · exact hO g (mem_allHPs_of_box h2)
  -- Step B4: Prove `IsGuarded` for `h_new` using `wStar := mStar • tVec + hStar.normal`!
  let wStar : Point := mStar • tVec + hStar.normal
  have hguard_new : IsGuarded M H i (insert h_new H_cur) h₀ cStar h_new := by
    right
    have hmulStar : αOf gStar * mStar = -βOf gStar := by
      dsimp only [mStar, mOf]; exact mul_div_cancel₀ _ hαStar_pos.ne'
    have ha_in_next : a ∈ polySet M (insert h_new H_cur) := by
      intro g hg
      rcases mem_allHPs_iff.mp hg with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | h1'
        · rw [HalfPlane2D.eval_neg, hgStar_0]; norm_num
        · exact ha_cur g (mem_allHPs_of_mem h1')
      · exact ha_cur g (mem_allHPs_of_box h2)
    have ha_cStar : h₀.a * a 0 + h₀.b * a 1 ≤ cStar := by
      simp only [hStar, HalfPlane2D.eval_eq, HalfPlane2D.withC_a, HalfPlane2D.withC_b,
        HalfPlane2D.withC_c] at ha_hStar; linarith
    have ha_hnew : h_new.eval a = 0 := by rw [HalfPlane2D.eval_neg, hgStar_0, neg_zero]
    have hw_y : yC (a + wStar) = 1 := by
      change hStar.eval (a + (mStar • tVec + hStar.normal)) = 1
      have hrew : a + (mStar • tVec + hStar.normal) =
          (a + (mStar * σ) • hStar.tangent) + (1 : ℝ) • hStar.normal := by
        simp only [tVec, smul_smul, one_smul]; abel
      rw [hrew, hStar.eval_add_normal, hStar.eval_add_tangent, ha_hStar, zero_add]
    have hw_ne : wStar ≠ 0 := fun h0 ↦ by
      rw [h0, add_zero] at hw_y; change hStar.eval a = 1 at hw_y; linarith
    have hw_orth : h_new.a * wStar 0 + h_new.b * wStar 1 = 0 := by
      have h1 : gStar.a * wStar 0 + gStar.b * wStar 1 = 0 := by
        simp only [wStar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have : gStar.a * (mStar * tVec 0 + hStar.normal 0) +
            gStar.b * (mStar * tVec 1 + hStar.normal 1) =
              mStar * αOf gStar + βOf gStar := by
          simp only [αOf, βOf]; ring
        rw [this]; linarith
      simp only [h_new, HalfPlane2D.neg_a, HalfPlane2D.neg_b]; linarith
    have hone_side : ∀ p ∈ polyEdge M (insert h_new H_cur) h_new,
        ∃ r : ℝ, 0 ≤ r ∧ p = a + r • wStar := by
      intro p ⟨hp_set, hp_hnew⟩
      have hp_cur : p ∈ polySet M H_cur := polySet_anti (Finset.subset_insert _ _) hp_set
      have hp_g : gStar.eval p = 0 := by rw [HalfPlane2D.eval_neg] at hp_hnew; linarith
      rw [hdot_eval gStar p, hgStar_0, zero_add] at hp_g
      change αOf gStar * xC p + βOf gStar * yC p = 0 at hp_g
      have hfac : αOf gStar * (xC p - mStar * yC p) = αOf gStar * xC p + βOf gStar * yC p := by
        linear_combination -yC p * hmulStar
      have hx_eq : xC p = mStar * yC p := by nlinarith only [hp_g, hfac, hαStar_pos]
      have hy_nn : 0 ≤ yC p := by
        have hp_x := hQ_ge_mL p hp_cur; nlinarith only [hp_x, hx_eq, hmL_lt]
      refine ⟨yC p, hy_nn, ?_⟩
      conv_lhs => rw [hcoord p]
      rw [hx_eq]
      ext c; fin_cases c <;> (simp [wStar]; ring)
    -- Immediate contact along `a + r • wStar` for small `r > 0`!
    have hq₀_xm : xC q₀ < mStar * yC q₀ := by
      have h2 : gStar.eval q₀ < 0 := hq₀_j₁ gStar (mem_allHPs_of_mem hgStar_Hj)
      rw [hdot_eval gStar q₀, hgStar_0, zero_add] at h2
      change αOf gStar * xC q₀ + βOf gStar * yC q₀ < 0 at h2
      have hfac : αOf gStar * (xC q₀ - mStar * yC q₀) = αOf gStar * xC q₀ + βOf gStar * yC q₀ := by
        linear_combination -yC q₀ * hmulStar
      nlinarith only [h2, hfac, hαStar_pos]
    have hdir_cur : ∀ g ∈ allHPs M H_cur, g.eval a = 0 →
      g.a * wStar 0 + g.b * wStar 1 < 0 := by
      intro g hg hga
      have hb_le : g.eval (a + L_edge • tVec) ≤ 0 :=
        (polySet_anti (Finset.subset_insert _ _) hb_mem) g hg
      rw [g.eval_add_smul, hga, zero_add] at hb_le
      have hα_le : αOf g ≤ 0 := by
        change L_edge * αOf g ≤ 0 at hb_le; nlinarith only [hb_le, hL_pos]
      have hq₀_lt : g.eval q₀ < 0 := hq₀_cur g hg
      rw [hdot_eval g q₀, hga, zero_add] at hq₀_lt
      change αOf g * xC q₀ + βOf g * yC q₀ < 0 at hq₀_lt
      have hdot_w : g.a * wStar 0 + g.b * wStar 1 = αOf g * mStar + βOf g := by
        simp only [wStar, αOf, βOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdot_w]
      have hprod : (αOf g * mStar + βOf g) * yC q₀ < 0 := by
        nlinarith only [hq₀_lt, hq₀_xm, hα_le, hq₀_y]
      nlinarith only [hprod, hq₀_y]
    have hdir_Pj₁ : ∀ g ∈ allHPs M (H j₁), g.eval a = 0 →
      g.a * wStar 0 + g.b * wStar 1 ≤ 0 := by
      intro g hg hga
      have hdot_w : g.a * wStar 0 + g.b * wStar 1 = αOf g * mStar + βOf g := by
        simp only [wStar, αOf, βOf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdot_w]
      by_cases hα : αOf g ≤ 0
      · have hq₀_lt : g.eval q₀ < 0 := hq₀_j₁ g hg
        rw [hdot_eval g q₀, hga, zero_add] at hq₀_lt
        change αOf g * xC q₀ + βOf g * yC q₀ < 0 at hq₀_lt
        have hprod : (αOf g * mStar + βOf g) * yC q₀ < 0 := by
          nlinarith only [hq₀_lt, hq₀_xm, hα, hq₀_y]
        nlinarith only [hprod, hq₀_y]
      · push Not at hα
        have hg_Hj : g ∈ H j₁ := by
          rcases mem_allHPs_iff.mp hg with h1 | h2
          · exact h1
          · exfalso
            have hb_box : g.eval (a + L_edge • tVec) ≤ 0 := hb_mem g (mem_allHPs_of_box h2)
            rw [g.eval_add_smul, hga, zero_add] at hb_box
            change L_edge * αOf g ≤ 0 at hb_box
            nlinarith only [hb_box, hL_pos, hα]
        have hg_Gpos : g ∈ Gpos := Finset.mem_filter.mpr ⟨hg_Hj, hga, hα⟩
        have hm_le : mStar ≤ mOf g := hgStar_min g hg_Gpos
        have hmul_g : αOf g * mOf g = -βOf g := by
          dsimp only [mOf]; exact mul_div_cancel₀ _ hα.ne'
        have hfac : αOf g * (mStar - mOf g) = αOf g * mStar + βOf g := by
          linear_combination -hmul_g
        nlinarith only [hfac, hm_le, hα]
    let negs := (allHPs M H_cur ∪ allHPs M (H j₁)).filter fun g ↦ g.eval a < 0
    let term (g : HalfPlane2D) : ℝ := (-g.eval a) / (|g.a * wStar 0 + g.b * wStar 1| + 1)
    let ε₀ : ℝ :=
      if hne' : negs.Nonempty then (negs.image term).min' (hne'.image _) else 1
    have hε₀ : 0 < ε₀ := by
      dsimp only [ε₀]
      split_ifs with hne'
      · have hm := Finset.min'_mem (negs.image term) (hne'.image _)
        rcases Finset.mem_image.mp hm with ⟨g, hg, hge⟩
        rw [← hge]; dsimp only [term]
        exact div_pos (by linarith [(Finset.mem_filter.mp hg).2])
          (by linarith [abs_nonneg (g.a * wStar 0 + g.b * wStar 1)])
      · exact zero_lt_one
    refine ⟨j₁, hj₁_ne, a, wStar, ha_in_next, ha_cStar, ha_hnew, hw_ne, hw_orth, hone_side,
      ε₀, hε₀, fun r hr ↦ ?_⟩
    have hneg_lt : ∀ g ∈ negs, g.eval (a + r • wStar) < 0 := fun g hg ↦ by
      have hne' : negs.Nonempty := ⟨g, hg⟩
      have hle_t : ε₀ ≤ term g := by
        simp only [ε₀, hne', ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
      have hr_lt : r < term g := lt_of_lt_of_le hr.2 hle_t
      have hden : 0 < |g.a * wStar 0 + g.b * wStar 1| + 1 :=
        by linarith [abs_nonneg (g.a * wStar 0 + g.b * wStar 1)]
      have hmul : r * (|g.a * wStar 0 + g.b * wStar 1| + 1) < -g.eval a :=
        (lt_div_iff₀ hden).mp hr_lt
      have habs : g.a * wStar 0 + g.b * wStar 1 ≤ |g.a * wStar 0 + g.b * wStar 1| :=
        le_abs_self _
      rw [g.eval_add_smul]
      nlinarith only [hmul, habs, hr.1]
    refine ⟨?_, ?_⟩
    · rw [Finset.erase_insert hhnew_not_cur]
      intro g hg
      rcases eq_or_lt_of_le (ha_cur g hg) with hga | hga
      · rw [g.eval_add_smul, hga, zero_add]
        exact mul_neg_of_pos_of_neg hr.1 (hdir_cur g hg hga)
      · exact hneg_lt g (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hg, hga⟩)
    · intro g hg
      rcases eq_or_lt_of_le (ha_Pj₁ g hg) with hga | hga
      · rw [g.eval_add_smul, hga, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos hr.1.le (hdir_Pj₁ g hg hga)
      · exact (hneg_lt g (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hg, hga⟩)).le
  refine ⟨h_new, j₁, hj₁_ne, ⟨zn (subIdx 0), hzk_cur 0, hzk_j₁ 0⟩, hhnew_not_box, hhnew_not_cur,
    hhnew_contains_star, hopen_next_ne, hguard_new, ?_⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h1 : h_new.eval z < 0 := hz1 h_new (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
  have h2 : gStar.eval z < 0 := hz2 gStar (mem_allHPs_of_mem hgStar_Hj)
  rw [HalfPlane2D.eval_neg] at h1; linarith

/-- Inner induction: given an unblocked active edge `h₀ ∈ H i`, eliminate `h₀` by iteratively
pushing `h₀` outward and inserting permanently guarded bounding half-planes of blocking polygons
until no blocking polygons remain in `Active(H_cur)` or `h₀` becomes blocked/inactive. -/
private theorem inner_eliminate_edge [DecidableEq HalfPlane2D] {M : ℝ} (hM : 0 ≤ M) {m : ℕ}
    {H : Fin m → Finset HalfPlane2D}
    (hne : ∀ j : Fin m, (polyOpen M (H j)).Nonempty)
    (_hdisj : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (polyOpen M (H j₁)) (polyOpen M (H j₂)))
    (i : Fin m) {h₀ : HalfPlane2D} (_hh₀ : h₀ ∈ H i) :
    ∀ (k : ℕ) (H_cur : Finset HalfPlane2D) (c_cur : ℝ),
      {j : Fin m | j ≠ i ∧ (polyOpen M H_cur ∩ polyOpen M (H j)).Nonempty}.ncard ≤ k →
      (∀ h ∈ H_cur, h ∉ boxHPs M) →
      (H i).erase h₀ ⊆ H_cur →
      h₀.c ≤ c_cur →
      polySet M (H i) ⊆ polySet M (insert (h₀.withC c_cur) H_cur) →
      (∀ j : Fin m, j ≠ i →
        Disjoint (polyOpen M (insert (h₀.withC c_cur) H_cur)) (polyOpen M (H j))) →
      (∀ h ∈ H_cur, h ∉ (H i).erase h₀ → IsGuarded M H i H_cur h₀ c_cur h) →
      ∃ H_final : Finset HalfPlane2D,
        (∀ h ∈ H_final, h ∉ boxHPs M) ∧
        polySet M (H i) ⊆ polySet M H_final ∧
        (H i).erase h₀ ⊆ H_final ∧
        (∀ j : Fin m, j ≠ i → Disjoint (polyOpen M H_final) (polyOpen M (H j))) ∧
        (∀ h ∈ H_final, (edgeRelint M H_final h).Nonempty → h ∉ (H i).erase h₀ →
          ∃ j : Fin m, j ≠ i ∧ (edgeRelint M H_final h ∩ polySet M (H j)).Nonempty) := by
  classical
  intro k
  induction k with
  | zero =>
    intro H_cur c_cur hk hnb hbase _ hsub_P hdisj_P hguard
    have hdisj_all : ∀ j : Fin m, j ≠ i → Disjoint (polyOpen M H_cur) (polyOpen M (H j)) := by
      intro j hji
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hj_in : j ∈ {j : Fin m | j ≠ i ∧ (polyOpen M H_cur ∩ polyOpen M (H j)).Nonempty} :=
        ⟨hji, Set.nonempty_iff_ne_empty.mpr hne_int⟩
      have hpos : 0 < {j : Fin m | j ≠ i ∧ (polyOpen M H_cur ∩ polyOpen M (H j)).Nonempty}.ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hj_in⟩
      omega
    refine ⟨H_cur, hnb, hsub_P.trans (polySet_anti (Finset.subset_insert _ _)), hbase,
      hdisj_all, fun h hh hrel hnot ↦ ?_⟩
    exact (hguard h hh hnot).blocked_of_relint_nonempty hrel (hnb h hh)
  | succ k ih =>
    intro H_cur c_cur hk hnb hbase hc_ge hsub_P hdisj_P hguard
    let Act : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
      j ≠ i ∧ (polyOpen M H_cur ∩ polyOpen M (H j)).Nonempty
    by_cases hAct_empty : Act = ∅
    · have hdisj_all : ∀ j : Fin m, j ≠ i → Disjoint (polyOpen M H_cur) (polyOpen M (H j)) := by
        intro j hji
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_int
        have hj_in : j ∈ Act :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, Set.nonempty_iff_ne_empty.mpr hne_int⟩
        rw [hAct_empty] at hj_in; exact Finset.notMem_empty j hj_in
      refine ⟨H_cur, hnb, hsub_P.trans (polySet_anti (Finset.subset_insert _ _)), hbase,
        hdisj_all, fun h hh hrel hnot ↦ ?_⟩
      exact (hguard h hh hnot).blocked_of_relint_nonempty hrel (hnb h hh)
    · -- `Act` is nonempty: push `h₀.withC c` up to `cStar`!
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hAct_empty
      obtain ⟨hj₀_ne, z₀, hz₀_cur, hz₀_j₀⟩ := (Finset.mem_filter.mp hj₀).2
      let Cset : Set ℝ := {c : ℝ | c_cur ≤ c ∧ ∀ j : Fin m, j ≠ i →
        Disjoint (polyOpen M (insert (h₀.withC c) H_cur)) (polyOpen M (H j))}
      have hC_ne : Cset.Nonempty := ⟨c_cur, le_rfl, hdisj_P⟩
      have hC_bdd : BddAbove Cset := by
        refine ⟨h₀.a * z₀ 0 + h₀.b * z₀ 1, fun c hc ↦ ?_⟩
        by_contra hgt; push Not at hgt
        have hz₀_in : z₀ ∈ polyOpen M (insert (h₀.withC c) H_cur) := by
          intro g hg
          rcases mem_allHPs_iff.mp hg with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · simp only [HalfPlane2D.eval_eq, HalfPlane2D.withC_a, HalfPlane2D.withC_b,
                HalfPlane2D.withC_c]; linarith
            · exact hz₀_cur g (mem_allHPs_of_mem h1')
          · exact hz₀_cur g (mem_allHPs_of_box h2)
        exact Set.disjoint_left.mp (hc.2 j₀ hj₀_ne) hz₀_in hz₀_j₀
      let cStar := sSup Cset
      have hcStar_ge : c_cur ≤ cStar := le_csSup hC_bdd ⟨le_rfl, hdisj_P⟩
      let hStar := h₀.withC cStar
      have hP_sub_star : polySet M (insert (h₀.withC c_cur) H_cur) ⊆ polySet M (insert hStar H_cur)
        := by
        intro p hp g hg
        rcases mem_allHPs_iff.mp hg with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · have hle := hp (h₀.withC c_cur) (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
            simp only [hStar, HalfPlane2D.eval_eq, HalfPlane2D.withC_a, HalfPlane2D.withC_b,
              HalfPlane2D.withC_c] at hle ⊢; linarith
          · exact hp g (mem_allHPs_of_mem (Finset.mem_insert_of_mem h1'))
        · exact hp g (mem_allHPs_of_box h2)
      have hHi_sub_star : polySet M (H i) ⊆ polySet M (insert hStar H_cur) :=
        hsub_P.trans hP_sub_star
      have hopen_star_ne : (polyOpen M (insert hStar H_cur)).Nonempty := by
        obtain ⟨O, hO⟩ := hne i
        refine ⟨O, ?_⟩
        rw [← interior_polySet_eq] at hO ⊢
        exact interior_mono hHi_sub_star hO
      have hdisj_star : ∀ j : Fin m, j ≠ i →
          Disjoint (polyOpen M (insert hStar H_cur)) (polyOpen M (H j)) := by
        intro j hji
        rw [Set.disjoint_left]
        intro z hz_star hz_j
        have hlt : h₀.a * z 0 + h₀.b * z 1 < cStar := by
          have := hz_star hStar (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
          simp only [hStar, HalfPlane2D.eval_eq, HalfPlane2D.withC_a, HalfPlane2D.withC_b,
            HalfPlane2D.withC_c] at this; linarith
        obtain ⟨c, hc_mem, hc_gt⟩ := exists_lt_of_lt_csSup hC_ne hlt
        have hz_c : z ∈ polyOpen M (insert (h₀.withC c) H_cur) := by
          intro g hg
          rcases mem_allHPs_iff.mp hg with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · simp only [HalfPlane2D.eval_eq, HalfPlane2D.withC_a, HalfPlane2D.withC_b,
                HalfPlane2D.withC_c]; linarith
            · exact hz_star g (mem_allHPs_of_mem (Finset.mem_insert_of_mem h1'))
          · exact hz_star g (mem_allHPs_of_box h2)
        exact Set.disjoint_left.mp (hc_mem.2 j hji) hz_c hz_j
      -- Case A: `hStar` is in `boxHPs M`, or has empty `edgeRelint`, or is blocked in `edgeRelint`!
      by_cases hbox : hStar ∈ boxHPs M
      · -- `hStar ∈ boxHPs M`: `polySet M (insert hStar H_cur) = polySet M H_cur`, drop `hStar`.
        have heq_set : polySet M (insert hStar H_cur) = polySet M H_cur :=
          polySet_insert_box hbox (fun _ ↦ Finset.mem_insert)
        have heq_open : polyOpen M (insert hStar H_cur) = polyOpen M H_cur := by
          rw [← interior_polySet_eq, ← interior_polySet_eq, heq_set]
        refine ⟨H_cur, hnb, heq_set ▸ hHi_sub_star, hbase,
          fun j hji ↦ heq_open ▸ hdisj_star j hji, fun h hh hrel hnot ↦ ?_⟩
        exact (hguard h hh hnot).blocked_of_relint_nonempty hrel (hnb h hh)
      · by_cases hterm : edgeRelint M (insert hStar H_cur) hStar = ∅ ∨
            ∃ j : Fin m, j ≠ i ∧
              (edgeRelint M (insert hStar H_cur) hStar ∩ polySet M (H j)).Nonempty
        · -- Stop with `H_final = insert hStar H_cur`!
          have hnb' : ∀ h ∈ insert hStar H_cur, h ∉ boxHPs M := by
            intro h hh; rcases Finset.mem_insert.mp hh with rfl | hh'
            · exact hbox
            · exact hnb h hh'
          refine ⟨insert hStar H_cur, hnb', hHi_sub_star, hbase.trans (Finset.subset_insert _ _),
            hdisj_star, fun h hh hrel hnot ↦ ?_⟩
          by_cases hheq : h = hStar
          · subst hheq
            rcases hterm with hemp | hblk
            · rw [hemp] at hrel; exact absurd hrel Set.not_nonempty_empty
            · exact hblk
          · have hh_cur : h ∈ H_cur := (Finset.mem_insert.mp hh).resolve_left hheq
            have hg' := (hguard h hh_cur hnot).insertHP hcStar_ge hh_cur (Ne.symm hheq)
              hopen_star_ne (fun p hp ↦ hp hStar (mem_allHPs_of_mem (Finset.mem_insert_self _ _)))
            exact hg'.blocked_of_relint_nonempty hrel (hnb h hh_cur)
        · -- Case B: `hStar ∉ boxHPs M`, `(edgeRelint M (insert hStar H_cur) hStar).Nonempty`.
          push Not at hterm
          obtain ⟨hrel_ne, hrel_unblk⟩ := hterm
          -- Find a blocking polygon `j₁ ∈ Act` touching an endpoint `a₀` of `polyEdge (insert hStar
          -- H_cur) hStar`!
          have hstep_ex : ∀ n : ℕ, ∃ j : Fin m, j ≠ i ∧
              ∃ z : Point, z ∈ polyOpen M (insert (h₀.withC (cStar + 1 / ((n : ℝ) + 1))) H_cur) ∧
                z ∈ polyOpen M (H j) := by
            intro n
            have hgt : cStar < cStar + 1 / ((n : ℝ) + 1) := by
              linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            have hnot_in : cStar + 1 / ((n : ℝ) + 1) ∉ Cset := fun hm ↦
              not_lt_of_ge (le_csSup hC_bdd hm) hgt
            simp only [Cset, Set.mem_ofPred_eq, not_and, not_forall] at hnot_in
            obtain ⟨j, hji, hnd⟩ := hnot_in (by linarith)
            rw [Set.not_disjoint_iff] at hnd
            obtain ⟨z, hz1, hz2⟩ := hnd
            exact ⟨j, hji, z, hz1, hz2⟩
          obtain ⟨h_new, j₁, hj₁_ne, hj₁_open, hhnew_not_box, hhnew_not_cur,
              hhnew_contains_star, hopen_next_ne, hguard_new, hdisj_j₁⟩ :=
            inner_step_caseB hM hopen_star_ne hdisj_star hrel_ne hrel_unblk hstep_ex
          have hj₁_act : j₁ ∈ Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_ne, hj₁_open⟩
          -- Recurse on `insert h_new H_cur` with `cStar` and `|Act'| ≤ k`!
          have hAct_lt : {j : Fin m |
              j ≠ i ∧ (polyOpen M (insert h_new H_cur) ∩ polyOpen M (H j)).Nonempty}.ncard ≤ k := by
            let Act' := Finset.univ.filter fun j : Fin m ↦
              j ≠ i ∧ (polyOpen M (insert h_new H_cur) ∩ polyOpen M (H j)).Nonempty
            have hAct_eq : (Act : Set (Fin m)) =
                {j : Fin m | j ≠ i ∧ (polyOpen M H_cur ∩ polyOpen M (H j)).Nonempty} := by
              ext j; simp [Act]
            have hAct'_eq : (Act' : Set (Fin m)) =
                {j : Fin m | j ≠ i ∧
                  (polyOpen M (insert h_new H_cur) ∩ polyOpen M (H j)).Nonempty} := by
              ext j; simp [Act']
            have hAct_le : Act.card ≤ k + 1 := by
              rw [← Set.ncard_coe_finset Act, hAct_eq]; exact hk
            have hsub_act : Act' ⊆ Act.erase j₁ := by
              intro j hj
              obtain ⟨hji, z, hz1, hz2⟩ := (Finset.mem_filter.mp hj).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji,
                z, polyOpen_anti (Finset.subset_insert _ _) hz1, hz2⟩⟩
              intro hjj1; subst hjj1
              exact Set.disjoint_left.mp hdisj_j₁ hz1 hz2
            have h1 := Finset.card_le_card hsub_act
            have h2 := Finset.card_erase_of_mem hj₁_act
            rw [← hAct'_eq, Set.ncard_coe_finset Act']
            omega
          have hnb_next : ∀ h ∈ insert h_new H_cur, h ∉ boxHPs M := by
            intro h hh; rcases Finset.mem_insert.mp hh with rfl | hh'
            · exact hhnew_not_box
            · exact hnb h hh'
          have hsub_P_next : polySet M (H i) ⊆ polySet M (insert hStar (insert h_new H_cur)) := by
            intro p hp g hg
            have hp_star := hHi_sub_star hp
            rcases mem_allHPs_iff.mp hg with h1 | h2
            · rcases Finset.mem_insert.mp h1 with rfl | h1'
              · exact hp_star hStar (mem_allHPs_of_mem (Finset.mem_insert_self _ _))
              · rcases Finset.mem_insert.mp h1' with rfl | h1''
                · exact hhnew_contains_star p hp_star
                · exact hp_star g (mem_allHPs_of_mem (Finset.mem_insert_of_mem h1''))
            · exact hp_star g (mem_allHPs_of_box h2)
          have hdisj_next : ∀ j : Fin m, j ≠ i →
              Disjoint (polyOpen M (insert hStar (insert h_new H_cur))) (polyOpen M (H j)) := by
            intro j hji
            exact (hdisj_star j hji).mono_left
              (polyOpen_anti (Finset.insert_subset_insert hStar (Finset.subset_insert h_new H_cur)))
          have hguard_next : ∀ h ∈ insert h_new H_cur, h ∉ (H i).erase h₀ →
              IsGuarded M H i (insert h_new H_cur) h₀ cStar h := by
            intro h hh hnot
            rcases Finset.mem_insert.mp hh with rfl | hh'
            · exact hguard_new
            · have hne_h : h_new ≠ h := fun heq ↦ hhnew_not_cur (heq ▸ hh')
              exact (hguard h hh' hnot).insertHP hcStar_ge hh' hne_h
                hopen_next_ne hhnew_contains_star
          exact ih (insert h_new H_cur) cStar hAct_lt hnb_next
            (hbase.trans (Finset.subset_insert _ _)) (le_trans hc_ge hcStar_ge)
            hsub_P_next hdisj_next hguard_next


/-! ### Part 4b: Outer Induction Eliminating All Unblocked Non-Box Edges -/

private lemma edgeRelint_mono {M : ℝ} {H₁ H₂ : Finset HalfPlane2D} {h : HalfPlane2D}
    (hsub : polySet M H₁ ⊆ polySet M H₂) :
    edgeRelint M H₁ h ⊆ edgeRelint M H₂ h := by
  rintro p ⟨⟨hp1, hp2⟩, ε, hε, hseg⟩
  exact ⟨⟨hsub hp1, hp2⟩, ε, hε, fun t ht ↦ hsub (hseg t ht)⟩

private lemma polyOpen_mono_of_polySet_subset {M : ℝ} {H₁ H₂ : Finset HalfPlane2D}
    (hsub : polySet M H₁ ⊆ polySet M H₂) :
    polyOpen M H₁ ⊆ polyOpen M H₂ := by
  rw [← interior_polySet_eq, ← interior_polySet_eq]
  exact interior_mono hsub

private noncomputable def unblockedCount (M : ℝ) {m : ℕ} (H : Fin m → Finset HalfPlane2D) : ℕ := by
  classical
  exact ∑ i : Fin m, ((H i).filter fun h ↦ ¬ IsBlocked M H i h).card

/-- Outer induction: starting from any interior-disjoint configuration `H₀` of bounded polygons
with no explicit box half-planes, we obtain an expanded interior-disjoint configuration `H`
where every active half-plane `h ∈ H i` is blocked in its relative interior by some `P_j`. -/
private lemma exists_all_blocked_config {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (H₀ : Fin m → Finset HalfPlane2D)
    (hnb₀ : ∀ i : Fin m, ∀ h ∈ H₀ i, h ∉ boxHPs M)
    (hne₀ : ∀ i : Fin m, (polyOpen M (H₀ i)).Nonempty)
    (hdisj₀ : Pairwise fun i j : Fin m ↦ Disjoint (polyOpen M (H₀ i)) (polyOpen M (H₀ j))) :
    ∃ H : Fin m → Finset HalfPlane2D,
      (∀ i : Fin m, ∀ h ∈ H i, h ∉ boxHPs M) ∧
      (∀ i : Fin m, polySet M (H₀ i) ⊆ polySet M (H i)) ∧
      (∀ i : Fin m, (polyOpen M (H i)).Nonempty) ∧
      (Pairwise fun i j : Fin m ↦ Disjoint (polyOpen M (H i)) (polyOpen M (H j))) ∧
      (∀ i : Fin m, ∀ h ∈ H i, IsBlocked M H i h) := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ H : Fin m → Finset HalfPlane2D, unblockedCount M H = N →
      (∀ i : Fin m, ∀ h ∈ H i, h ∉ boxHPs M) →
      (∀ i : Fin m, (polyOpen M (H i)).Nonempty) →
      (Pairwise fun i j : Fin m ↦ Disjoint (polyOpen M (H i)) (polyOpen M (H j))) →
      ∃ H' : Fin m → Finset HalfPlane2D,
        (∀ i : Fin m, ∀ h ∈ H' i, h ∉ boxHPs M) ∧
        (∀ i : Fin m, polySet M (H i) ⊆ polySet M (H' i)) ∧
        (∀ i : Fin m, (polyOpen M (H' i)).Nonempty) ∧
        (Pairwise fun i j : Fin m ↦ Disjoint (polyOpen M (H' i)) (polyOpen M (H' j))) ∧
        (∀ i : Fin m, ∀ h ∈ H' i, IsBlocked M H' i h) by
    exact hmain (unblockedCount M H₀) H₀ rfl hnb₀ hne₀ hdisj₀
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro H hN hnb hne hdisj
    by_cases hall : ∀ i : Fin m, ∀ h ∈ H i, IsBlocked M H i h
    · exact ⟨H, hnb, fun _ ↦ Set.Subset.rfl, hne, hdisj, hall⟩
    · push Not at hall
      obtain ⟨i₀, h₀, hh₀, hunblk⟩ := hall
      have hcard_act : {j : Fin m |
          j ≠ i₀ ∧ (polyOpen M ((H i₀).erase h₀) ∩ polyOpen M (H j)).Nonempty}.ncard ≤ m :=
        (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
      have hwithC_self : insert (h₀.withC h₀.c) ((H i₀).erase h₀) = H i₀ := by
        have : h₀.withC h₀.c = h₀ := HalfPlane2D.ext_iff.mpr ⟨rfl, rfl, rfl⟩
        rw [this, Finset.insert_erase hh₀]
      obtain ⟨H_final, hnb_f, hsub_f, _, hdisj_f, hnew_blk⟩ :=
        inner_eliminate_edge hM hne hdisj i₀ hh₀ m ((H i₀).erase h₀) h₀.c hcard_act
          (fun h hh ↦ hnb i₀ h (Finset.mem_of_mem_erase hh)) Finset.Subset.rfl le_rfl
          (by rw [hwithC_self]) (fun j hji ↦ by rw [hwithC_self]; exact hdisj hji.symm)
          (fun h hh hnot ↦ absurd hh hnot)
      have hopen_f_ne : (polyOpen M H_final).Nonempty :=
        (hne i₀).mono (polyOpen_mono_of_polySet_subset hsub_f)
      obtain ⟨H_pr, hpr_sub, hpr_set, hpr_open, hpr_rel⟩ :=
        exists_pruned_subset H_final hopen_f_ne
      let H₁ : Fin m → Finset HalfPlane2D := Function.update H i₀ H_pr
      have hH₁_eq_self : H₁ i₀ = H_pr := Function.update_self i₀ H_pr H
      have hH₁_eq_ne : ∀ j : Fin m, j ≠ i₀ → H₁ j = H j :=
        fun j hj ↦ Function.update_of_ne hj H_pr H
      have hsub_1 : ∀ i : Fin m, polySet M (H i) ⊆ polySet M (H₁ i) := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; rw [hH₁_eq_self, hpr_set]; exact hsub_f
        · rw [hH₁_eq_ne i hi]
      have hnb_1 : ∀ i : Fin m, ∀ h ∈ H₁ i, h ∉ boxHPs M := fun i h hh ↦ by
        by_cases hi : i = i₀
        · subst hi; rw [hH₁_eq_self] at hh; exact hnb_f h (hpr_sub hh)
        · rw [hH₁_eq_ne i hi] at hh; exact hnb i h hh
      have hne_1 : ∀ i : Fin m, (polyOpen M (H₁ i)).Nonempty := fun i ↦
        (hne i).mono (polyOpen_mono_of_polySet_subset (hsub_1 i))
      have hdisj_1 : Pairwise fun i j : Fin m ↦ Disjoint (polyOpen M (H₁ i)) (polyOpen M (H₁ j))
        := by
        intro a b hab
        by_cases ha : a = i₀
        · subst ha
          rw [hH₁_eq_self, hpr_open, hH₁_eq_ne b hab.symm]
          exact hdisj_f b hab.symm
        · by_cases hb : b = i₀
          · subst hb
            rw [hH₁_eq_self, hpr_open, hH₁_eq_ne a hab]
            exact (hdisj_f a hab).symm
          · rw [hH₁_eq_ne a ha, hH₁_eq_ne b hb]; exact hdisj hab
      have hblk_mono : ∀ (i : Fin m) (h : HalfPlane2D),
          IsBlocked M H i h → IsBlocked M H₁ i h := by
        rintro i h ⟨j, hji, p, hp1, hp2⟩
        exact ⟨j, hji, p, edgeRelint_mono (hsub_1 i) hp1, hsub_1 j hp2⟩
      have hcount_lt_i₀ :
          ((H₁ i₀).filter fun h ↦ ¬ IsBlocked M H₁ i₀ h).card <
          ((H i₀).filter fun h ↦ ¬ IsBlocked M H i₀ h).card := by
        have hsub_er : ((H₁ i₀).filter fun h ↦ ¬ IsBlocked M H₁ i₀ h) ⊆
            ((H i₀).filter fun h ↦ ¬ IsBlocked M H i₀ h).erase h₀ := by
          intro h hh
          obtain ⟨hh_pr, hnot_blk⟩ := Finset.mem_filter.mp (hH₁_eq_self ▸ hh)
          have hh_er : h ∈ (H i₀).erase h₀ := by
            by_contra hnot_er
            obtain ⟨j, hji, p, hp1, hp2⟩ :=
              hnew_blk h (hpr_sub hh_pr)
                ((hpr_rel h hh_pr).mono (edgeRelint_mono hpr_set.subset)) hnot_er
            exact hnot_blk ⟨j, hji, p,
              by rw [hH₁_eq_self]; exact edgeRelint_mono hpr_set.symm.subset hp1,
              by rw [hH₁_eq_ne j hji]; exact hp2⟩
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh_er).1,
            Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hh_er).2,
              fun hblk ↦ hnot_blk (hblk_mono i₀ h hblk)⟩⟩
        have hh₀_in : h₀ ∈ (H i₀).filter fun h ↦ ¬ IsBlocked M H i₀ h :=
          Finset.mem_filter.mpr ⟨hh₀, hunblk⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub_er) (Finset.card_erase_lt_of_mem hh₀_in)
      have hcount_le : ∀ j : Fin m,
          ((H₁ j).filter fun h ↦ ¬ IsBlocked M H₁ j h).card ≤
          ((H j).filter fun h ↦ ¬ IsBlocked M H j h).card := by
        intro j
        by_cases hj : j = i₀
        · rw [hj]; exact hcount_lt_i₀.le
        · rw [hH₁_eq_ne j hj]
          exact Finset.card_le_card fun h hh ↦ by
            obtain ⟨hhj, hnot⟩ := Finset.mem_filter.mp hh
            exact Finset.mem_filter.mpr ⟨hhj, fun hblk ↦ hnot (hblk_mono j h hblk)⟩
      have hN_lt : unblockedCount M H₁ < N := by
        rw [← hN]; unfold unblockedCount
        exact Finset.sum_lt_sum (fun j _ ↦ hcount_le j) ⟨i₀, Finset.mem_univ _, hcount_lt_i₀⟩
      obtain ⟨H₂, hnb₂, hsub₂, hne₂, hdisj₂, hblk₂⟩ :=
        ih (unblockedCount M H₁) hN_lt H₁ rfl hnb_1 hne_1 hdisj_1
      exact ⟨H₂, hnb₂, fun i ↦ (hsub_1 i).trans (hsub₂ i), hne₂, hdisj₂, hblk₂⟩

/-! ### Part 5: Hahn–Banach Initialization, Line Perturbation, and Main Theorems -/

/-- Separate any `m` nonempty finite point sets with pairwise-disjoint convex hulls into
strictly enclosing bounded open polygons `polyOpen M (H₀ i)` inside `(-M, M)²`. -/
private lemma exists_init_config {m : ℕ} (K : Fin m → Finset Point)
    (hneK : ∀ i : Fin m, (K i).Nonempty)
    (hdisjK : Pairwise fun i j : Fin m ↦
      Disjoint (convexHull ℝ (K i : Set Point)) (convexHull ℝ (K j : Set Point))) :
    ∃ (M : ℝ) (H₀ : Fin m → Finset HalfPlane2D),
      0 < M ∧
      (∀ i : Fin m, ∀ h ∈ H₀ i, h ∉ boxHPs M) ∧
      (∀ i : Fin m, convexHull ℝ (K i : Set Point) ⊆ polyOpen M (H₀ i)) ∧
      (Pairwise fun i j : Fin m ↦ Disjoint (polyOpen M (H₀ i)) (polyOpen M (H₀ j))) := by
  classical
  let M : ℝ := 1 + ∑ i : Fin m, ∑ p ∈ K i, (|p 0| + |p 1|)
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin m, ∑ p ∈ K i, (|p 0| + |p 1|) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦ by positivity
    dsimp only [M]; linarith
  have hK_box : ∀ i : Fin m, ∀ p ∈ convexHull ℝ (K i : Set Point), |p 0| < M ∧ |p 1| < M := by
    intro i p hp
    have hconv : Convex ℝ {x : Point | |x 0| < M ∧ |x 1| < M} := by
      intro x hx y hy u v hu hv huv
      change |x 0| < M ∧ |x 1| < M at hx
      change |y 0| < M ∧ |y 1| < M at hy
      change |(u • x + v • y) 0| < M ∧ |(u • x + v • y) 1| < M
      constructor
      · have h1 : |(u • x + v • y) 0| ≤ u * |x 0| + v * |y 0| := by
          calc |u * x 0 + v * y 0| ≤ |u * x 0| + |v * y 0| := abs_add_le _ _
            _ = u * |x 0| + v * |y 0| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        have hsum : u * M + v * M = M := by linear_combination M * huv
        rcases eq_or_lt_of_le hu with rfl | hup
        · have hv1 : v = 1 := by linarith
          rw [hv1] at h1 ⊢; rw [zero_mul, zero_add, one_mul] at h1; linarith
        · linarith [mul_lt_mul_of_pos_left hx.1 hup, mul_le_mul_of_nonneg_left hy.1.le hv]
      · have h1 : |(u • x + v • y) 1| ≤ u * |x 1| + v * |y 1| := by
          calc |u * x 1 + v * y 1| ≤ |u * x 1| + |v * y 1| := abs_add_le _ _
            _ = u * |x 1| + v * |y 1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        have hsum : u * M + v * M = M := by linear_combination M * huv
        rcases eq_or_lt_of_le hu with rfl | hup
        · have hv1 : v = 1 := by linarith
          rw [hv1] at h1 ⊢; rw [zero_mul, zero_add, one_mul] at h1; linarith
        · linarith [mul_lt_mul_of_pos_left hx.2 hup, mul_le_mul_of_nonneg_left hy.2.le hv]
    refine convexHull_min (fun q hq ↦ ?_) hconv hp
    have hqK : q ∈ K i := Finset.mem_coe.mp hq
    have hle1 : |q 0| + |q 1| ≤ ∑ p ∈ K i, (|p 0| + |p 1|) :=
      Finset.single_le_sum (f := fun p : Point ↦ |p 0| + |p 1|) (fun p _ ↦ by positivity) hqK
    have hle2 : ∑ p ∈ K i, (|p 0| + |p 1|) ≤ ∑ j : Fin m, ∑ p ∈ K j, (|p 0| + |p 1|) :=
      Finset.single_le_sum (f := fun j : Fin m ↦ ∑ p ∈ K j, (|p 0| + |p 1|))
        (fun j _ ↦ Finset.sum_nonneg fun p _ ↦ by positivity) (Finset.mem_univ i)
    exact ⟨by dsimp only [M]; linarith [abs_nonneg (q 1)],
      by dsimp only [M]; linarith [abs_nonneg (q 0)]⟩
  have hsep : ∀ (i j : Fin m), i < j →
      ∃ h : HalfPlane2D, (∀ p ∈ convexHull ℝ (K i : Set Point), h.eval p < 0) ∧
        (∀ q ∈ convexHull ℝ (K j : Set Point), 0 < h.eval q) := by
    intro i j hij
    have hc_i : IsCompact (convexHull ℝ (K i : Set Point)) :=
      (K i).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hc_j : IsClosed (convexHull ℝ (K j : Set Point)) :=
      ((K j).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) hc_i (convex_convexHull ℝ _) hc_j (hdisjK hij.ne)
    let a : ℝ := f (pt 1 0)
    let b : ℝ := f (pt 0 1)
    let c : ℝ := (u + v) / 2
    have hf_eq : ∀ p : Point, f p = a * p 0 + b * p 1 := fun p ↦ by
      have hp : p = p 0 • pt 1 0 + p 1 • pt 0 1 := by
        ext k; fin_cases k <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a, b]; ring
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨p₀, hp₀⟩ := hneK i
      obtain ⟨q₀, hq₀⟩ := hneK j
      have h1 := hfu p₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₀))
      have h2 := hfv q₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hq₀))
      rw [hf_eq, h0.1, h0.2] at h1 h2; linarith
    refine ⟨mkUnitHalfPlane a b c hne, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rw [mkUnitHalfPlane_eval]
      have hsqrt : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
        Real.sqrt_pos.mpr (by rcases hne with ha | hb <;> positivity)
      have hneg : a * p 0 + b * p 1 - c < 0 := by
        have := hfu p hp; rw [hf_eq] at this; dsimp only [c]; linarith
      exact div_neg_of_neg_of_pos hneg hsqrt
    · rw [mkUnitHalfPlane_eval]
      have hsqrt : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
        Real.sqrt_pos.mpr (by rcases hne with ha | hb <;> positivity)
      exact div_pos (by have := hfv q hq; rw [hf_eq] at this; dsimp only [c]; linarith) hsqrt
  let sepHP (i j : Fin m) : HalfPlane2D :=
    if h : i < j then Classical.choose (hsep i j h)
    else if h' : j < i then (Classical.choose (hsep j i h')).neg
    else ⟨1, 0, 0, by norm_num⟩
  have hsep_lt : ∀ {i j : Fin m}, i ≠ j →
      ∀ p ∈ convexHull ℝ (K i : Set Point), (sepHP i j).eval p < 0 := by
    intro i j hij p hp
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [sepHP, hlt, ↓reduceDIte]
      exact (Classical.choose_spec (hsep i j hlt)).1 p hp
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      simp only [sepHP, hnot, hgt, ↓reduceDIte, HalfPlane2D.eval_neg]
      linarith [(Classical.choose_spec (hsep j i hgt)).2 p hp]
  have hsep_gt : ∀ {i j : Fin m}, i ≠ j →
      ∀ q ∈ convexHull ℝ (K j : Set Point), 0 < (sepHP i j).eval q := by
    intro i j hij q hq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [sepHP, hlt, ↓reduceDIte]
      exact (Classical.choose_spec (hsep i j hlt)).2 q hq
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      simp only [sepHP, hnot, hgt, ↓reduceDIte, HalfPlane2D.eval_neg]
      linarith [(Classical.choose_spec (hsep j i hgt)).1 q hq]
  have hsep_symm : ∀ {i j : Fin m}, i < j → sepHP j i = (sepHP i j).neg := by
    intro i j hij
    have hnot : ¬ j < i := not_lt.mpr hij.le
    simp only [sepHP, hij, hnot, ↓reduceDIte]
  let H₀ (i : Fin m) : Finset HalfPlane2D :=
    (Finset.univ.erase i).image (sepHP i)
  refine ⟨M, H₀, hM_pos, ?_, ?_, ?_⟩
  · intro i h hh hbox
    rcases Finset.mem_image.mp hh with ⟨j, hj, rfl⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    obtain ⟨q₀, hq₀⟩ := hneK j
    have hq₀H : q₀ ∈ convexHull ℝ (K j : Set Point) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hq₀)
    have hpos := hsep_gt hji.symm q₀ hq₀H
    have hbox_neg : (sepHP i j).eval q₀ < 0 := by
      have hq₀_open : q₀ ∈ polyOpen M ∅ :=
        (mem_polyOpen_iff_box M ∅ q₀).mpr ⟨(hK_box j q₀ hq₀H).1, (hK_box j q₀ hq₀H).2,
          fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      exact hq₀_open (sepHP i j) (mem_allHPs_of_box hbox)
    linarith
  · intro i p hp
    refine (mem_polyOpen_iff_box M (H₀ i) p).mpr ⟨(hK_box i p hp).1, (hK_box i p hp).2, ?_⟩
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨j, hj, rfl⟩
    exact hsep_lt (Finset.mem_erase.mp hj).1.symm p hp
  · intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : (sepHP i j).eval z < 0 :=
        hzi _ (mem_allHPs_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm,
          Finset.mem_univ _⟩, rfl⟩))
      have h2 : (sepHP j i).eval z < 0 :=
        hzj _ (mem_allHPs_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij,
          Finset.mem_univ _⟩, rfl⟩))
      rw [hsep_symm hlt, HalfPlane2D.eval_neg] at h2
      linarith
    · have h1 : (sepHP i j).eval z < 0 :=
        hzi _ (mem_allHPs_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm,
          Finset.mem_univ _⟩, rfl⟩))
      have h2 : (sepHP j i).eval z < 0 :=
        hzj _ (mem_allHPs_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij,
          Finset.mem_univ _⟩, rfl⟩))
      rw [hsep_symm hgt, HalfPlane2D.eval_neg] at h1
      linarith

/-- Perturb every line in `L₀` slightly in its constant term `c` so that it avoids all points of
`S` while preserving strict separation of every pair of points in `S` already separated by `L₀`. -/
private lemma perturb_lines_avoiding {α : Type*} (S : Finset Point) (col : Point → α)
    (L₀ : Finset Line2D)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, col p ≠ col q → ∃ l ∈ L₀, l.StrictlySeparates p q) :
    ∃ L : Finset Line2D, LinesSeparate S col L ∧ L.card ≤ L₀.card := by
  classical
  have hpert : ∀ l : Line2D, ∃ l' : Line2D,
      (∀ p ∈ S, l'.eval p ≠ 0) ∧
      (∀ p ∈ S, ∀ q ∈ S, l.StrictlySeparates p q → l'.StrictlySeparates p q) := by
    intro l
    let nz := S.filter fun p ↦ l.eval p ≠ 0
    let δ : ℝ :=
      if hne : nz.Nonempty then (nz.image fun p ↦ |l.eval p|).min' (hne.image _) / 2 else 1
    have hδ : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · have hm := Finset.min'_mem (nz.image fun p ↦ |l.eval p|) (hne.image _)
        rcases Finset.mem_image.mp hm with ⟨p, hp, hpe⟩
        rw [← hpe]
        exact div_pos (abs_pos.mpr (Finset.mem_filter.mp hp).2) two_pos
      · exact zero_lt_one
    let bad : Finset ℝ := S.image fun p ↦ l.eval p
    have hinf : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨t, ht_Ioo, ht_not⟩ := (hinf.sdiff bad.finite_toSet).nonempty
    let l' : Line2D := ⟨l.a, l.b, l.c + t, l.ne_zero⟩
    have hl'_eval : ∀ p : Point, l'.eval p = l.eval p - t := fun p ↦ by
      simp only [l', Line2D.eval_eq]; ring
    refine ⟨l', fun p hp h0 ↦ ?_, fun p hp q hq hsep_l ↦ ?_⟩
    · rw [hl'_eval] at h0
      have ht_eq : l.eval p = t := by linarith
      exact ht_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, ht_eq⟩))
    · have ht_abs : |t| < δ := abs_lt.mpr ht_Ioo
      have hsign : ∀ x ∈ S, l.eval x ≠ 0 →
          (l.eval x < 0 → l'.eval x < 0) ∧ (0 < l.eval x → 0 < l'.eval x) := by
        intro x hx hnz
        have hx_nz : x ∈ nz := Finset.mem_filter.mpr ⟨hx, hnz⟩
        have hne : nz.Nonempty := ⟨x, hx_nz⟩
        have hδ_le : δ ≤ |l.eval x| / 2 := by
          simp only [δ, hne, ↓reduceDIte]
          exact div_le_div_of_nonneg_right
            (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx_nz, rfl⟩)) (by norm_num)
        have ht_lt : |t| < |l.eval x| := by linarith [abs_pos.mpr hnz]
        rw [hl'_eval]
        constructor
        · intro hlt
          rw [abs_of_neg hlt] at ht_lt
          linarith [(abs_lt.mp ht_lt).1]
        · intro hgt
          rw [abs_of_pos hgt] at ht_lt
          linarith [(abs_lt.mp ht_lt).2]
      rcases Line2D.strictlySeparates_iff.mp hsep_l with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩
      · exact Line2D.strictlySeparates_iff.mpr (Or.inl
          ⟨(hsign p hp hp1.ne).1 hp1, (hsign q hq hq1.ne').2 hq1⟩)
      · exact Line2D.strictlySeparates_iff.mpr (Or.inr
          ⟨(hsign p hp hp1.ne').2 hp1, (hsign q hq hq1.ne).1 hq1⟩)
  choose f hf_avoid hf_sep using hpert
  refine ⟨L₀.image f, linesSeparate_iff.mpr ⟨linesAvoid_iff.mpr ?_, ?_⟩, Finset.card_image_le⟩
  · intro l' hl' p hp
    rcases Finset.mem_image.mp hl' with ⟨l, _, rfl⟩
    exact hf_avoid l p hp
  · intro p hp q hq hcol
    obtain ⟨l, hl, hsep_l⟩ := hsep p hp q hq hcol
    exact ⟨f l, Finset.mem_image.mpr ⟨l, hl, rfl⟩, hf_sep l p hp q hq hsep_l⟩

/-- When `optPartition S col ≤ 1`, all points of `S` share the same color, so
`optLines S col = 0`. -/
theorem optLines_eq_zero_of_optPartition_le_one {α : Type*}
    {S : Finset Point} {col : Point → α} (h : optPartition S col ≤ 1) :
    optLines S col = 0 := by
  obtain ⟨P, hP, hcard⟩ := exists_optPartition S col
  have hP1 : P.card ≤ 1 := hcard.symm ▸ h
  have hsep0 : LinesSeparate S col ∅ := by
    rw [linesSeparate_iff, linesAvoid_iff]
    refine ⟨fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun p hp q hq hcol ↦ ?_⟩
    exfalso
    have hP' := isIslandPartition_iff.mp hP
    have hcov := hP'.2.1
    obtain ⟨I, hIP, hpI⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hp)
    obtain ⟨J, hJP, hqJ⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ hq)
    have hIJ : I = J := Finset.card_le_one.mp hP1 I hIP J hJP
    subst hIJ
    exact hcol ((hP'.1 I hIP).isMonochromatic.eq_of_mem hpI hqJ)
  exact Nat.eq_zero_of_le_zero ((optLines_le_card hsep0).trans (by simp))

/-- When `optPartition S col = 2`, a single line strictly separating the two convex hulls suffices,
so `optLines S col ≤ 1`. -/
theorem optLines_le_one_of_optPartition_eq_two {α : Type*}
    {S : Finset Point} {col : Point → α} (h : optPartition S col = 2) :
    optLines S col ≤ 1 := by
  classical
  obtain ⟨P, hP, hcard⟩ := exists_optPartition S col
  have hP2 : P.card = 2 := hcard.trans h
  obtain ⟨I₁, I₂, hne12, rfl⟩ := Finset.card_eq_two.mp hP2
  have hP' := isIslandPartition_iff.mp hP
  have hI₁ : IsMonochromaticIsland S col I₁ := hP'.1 I₁ (by simp)
  have hI₂ : IsMonochromaticIsland S col I₂ := hP'.1 I₂ (by simp)
  have hdisj : Disjoint (convexHull ℝ (I₁ : Set Point)) (convexHull ℝ (I₂ : Set Point)) :=
    hP'.2.2 (by simp) (by simp) hne12
  have hc₁ : IsCompact (convexHull ℝ (I₁ : Set Point)) := I₁.finite_toSet.isCompact_convexHull (𝕜 :=
    ℝ)
  have hc₂ : IsClosed (convexHull ℝ (I₂ : Set Point)) :=
    (I₂.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) hc₁ (convex_convexHull ℝ _) hc₂ hdisj
  let a : ℝ := f (pt 1 0)
  let b : ℝ := f (pt 0 1)
  let c : ℝ := (u + v) / 2
  have hf_eq : ∀ p : Point, f p = a * p 0 + b * p 1 := fun p ↦ by
    have hp : p = p 0 • pt 1 0 + p 1 • pt 0 1 := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [a, b]; ring
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    obtain ⟨p₀, hp₀⟩ := hI₁.nonempty
    obtain ⟨q₀, hq₀⟩ := hI₂.nonempty
    have h1 := hfu p₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp₀))
    have h2 := hfv q₀ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hq₀))
    rw [hf_eq, h0.1, h0.2] at h1 h2; linarith
  let l₀ : Line2D := ⟨a, b, c, hne⟩
  have hsep0 : ∀ p ∈ S, ∀ q ∈ S, col p ≠ col q → ∃ l ∈ ({l₀} : Finset Line2D),
      l.StrictlySeparates p q := by
    intro p hp q hq hcol
    refine ⟨l₀, Finset.mem_singleton_self l₀, ?_⟩
    have hcov := hP'.2.1
    have hp_mem : p ∈ I₁ ∨ p ∈ I₂ := by
      rcases Finset.mem_biUnion.mp (hcov.symm ▸ hp) with ⟨I, hI, hpI⟩
      rcases Finset.mem_insert.mp hI with rfl | hI'
      · exact Or.inl hpI
      · rw [Finset.mem_singleton.mp hI'] at hpI; exact Or.inr hpI
    have hq_mem : q ∈ I₁ ∨ q ∈ I₂ := by
      rcases Finset.mem_biUnion.mp (hcov.symm ▸ hq) with ⟨I, hI, hqI⟩
      rcases Finset.mem_insert.mp hI with rfl | hI'
      · exact Or.inl hqI
      · rw [Finset.mem_singleton.mp hI'] at hqI; exact Or.inr hqI
    have hl_neg : ∀ x ∈ I₁, l₀.eval x < 0 := fun x hx ↦ by
      have := hfu x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
      rw [hf_eq] at this; simp only [l₀, Line2D.eval_eq, c]; linarith
    have hl_pos : ∀ x ∈ I₂, 0 < l₀.eval x := fun x hx ↦ by
      have := hfv x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))
      rw [hf_eq] at this; simp only [l₀, Line2D.eval_eq, c]; linarith
    rcases hp_mem with hp1 | hp2 <;> rcases hq_mem with hq1 | hq2
    · exact absurd (hI₁.isMonochromatic.eq_of_mem hp1 hq1) hcol
    · exact Line2D.strictlySeparates_iff.mpr (Or.inl ⟨hl_neg p hp1, hl_pos q hq2⟩)
    · exact Line2D.strictlySeparates_iff.mpr (Or.inr ⟨hl_pos p hp2, hl_neg q hq1⟩)
    · exact absurd (hI₂.isMonochromatic.eq_of_mem hp2 hq2) hcol
  obtain ⟨L, hLsep, hLcard⟩ := perturb_lines_avoiding S col {l₀} hsep0
  exact (optLines_le_card hLsep).trans (hLcard.trans (by simp))

/-- **Edelsbrunner–Robison–Shen Separating-Line Bound** (`main.tex:642-650`, `main.tex:672`):
Every monochromatic island partition `P` of `(S, col)` with `3 ≤ P.card` induces a set `L` of at
most `3 * P.card - 6` separating lines avoiding `S`. -/
theorem exists_linesSeparate_of_islandPartition {α : Type*}
    {S : Finset Point} {col : Point → α} {P : Finset (Finset Point)}
    (hP : IsIslandPartition S col P) (h3 : 3 ≤ P.card) :
    ∃ L : Finset Line2D, LinesSeparate S col L ∧ L.card ≤ 3 * P.card - 6 := by
  classical
  let m := P.card
  let e : Fin m ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let K : Fin m → Finset Point := fun i ↦ (e i).1
  have hK_mem : ∀ i : Fin m, K i ∈ P := fun i ↦ (e i).2
  have hK_inj : Function.Injective K := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hP' := isIslandPartition_iff.mp hP
  have hneK : ∀ i : Fin m, (K i).Nonempty := fun i ↦ (hP'.1 (K i) (hK_mem i)).nonempty
  have hdisjK : Pairwise fun i j : Fin m ↦
      Disjoint (convexHull ℝ (K i : Set Point)) (convexHull ℝ (K j : Set Point)) :=
    fun i j hij ↦ hP'.2.2 (hK_mem i) (hK_mem j) (fun heq ↦ hij (hK_inj heq))
  obtain ⟨M, H₀, hM_pos, hnb₀, hsub₀, hdisj₀⟩ := exists_init_config K hneK hdisjK
  have hne₀ : ∀ i : Fin m, (polyOpen M (H₀ i)).Nonempty := fun i ↦ by
    obtain ⟨p, hp⟩ := hneK i
    exact ⟨p, hsub₀ i (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp))⟩
  obtain ⟨H, _, hsub_H, hne_H, hdisj_H, hblk_H⟩ :=
    exists_all_blocked_config hM_pos.le H₀ hnb₀ hne₀ hdisj₀
  obtain ⟨L₀, hL₀_card, hL₀_sep⟩ :=
    relint_contact_lines_le_three_mul_sub_six h3 hne_H hdisj_H hblk_H
  have hsep_S : ∀ p ∈ S, ∀ q ∈ S, col p ≠ col q → ∃ l ∈ L₀, l.StrictlySeparates p q := by
    intro p hp q hq hcol
    obtain ⟨I, hIP, hpI⟩ := Finset.mem_biUnion.mp (hP'.2.1.symm ▸ hp)
    obtain ⟨J, hJP, hqJ⟩ := Finset.mem_biUnion.mp (hP'.2.1.symm ▸ hq)
    let i : Fin m := e.symm ⟨I, hIP⟩
    let j : Fin m := e.symm ⟨J, hJP⟩
    have hKi : K i = I := by simp [K, i]
    have hKj : K j = J := by simp [K, j]
    have hij : i ≠ j := by
      intro heq
      have hIJ : I = J := hKi.symm.trans ((congr_arg K heq).trans hKj)
      subst hIJ
      exact hcol ((hP'.1 I hIP).isMonochromatic.eq_of_mem hpI hqJ)
    have hp_open : p ∈ polyOpen M (H i) :=
      polyOpen_mono_of_polySet_subset (hsub_H i)
        (hsub₀ i (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hKi.symm ▸ hpI))))
    have hq_open : q ∈ polyOpen M (H j) :=
      polyOpen_mono_of_polySet_subset (hsub_H j)
        (hsub₀ j (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hKj.symm ▸ hqJ))))
    exact hL₀_sep i j hij p hp_open q hq_open
  obtain ⟨L, hLsep, hLcard⟩ := perturb_lines_avoiding S col L₀ hsep_S
  exact ⟨L, hLsep, hLcard.trans hL₀_card⟩

/-- **Separating-Line Optimal Bound** (`main.tex:642-650`, `main.tex:672`):
For any colored point set `(S, col)` with `3 ≤ optPartition S col`,
`optLines S col ≤ 3 * optPartition S col - 6`. -/
theorem optLines_le_three_mul_optPartition_sub_six {α : Type*}
    {S : Finset Point} {col : Point → α} (h3 : 3 ≤ optPartition S col) :
    optLines S col ≤ 3 * optPartition S col - 6 := by
  obtain ⟨P, hP, hcard⟩ := exists_optPartition S col
  rw [← hcard] at h3 ⊢
  obtain ⟨L, hLsep, hLcard⟩ := exists_linesSeparate_of_islandPartition hP h3
  exact (optLines_le_card hLsep).trans hLcard

end Papers.arxiv_2402_13340
