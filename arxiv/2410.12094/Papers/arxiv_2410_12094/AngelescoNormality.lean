module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12094.AngelescoArcs
public import Papers.arxiv_2410_12094.AngelescoDeterminant
public import Papers.arxiv_2410_12094.AngelescoSimplex
public import Papers.arxiv_2410_12094.Normality

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Metric

/-!
# Normality of Angelesco Systems on the Unit Circle

Under standard Lean axioms, this module completes the standard-branch proof of `φ`-normality for
Angelesco systems on the complex unit circle `Circle`: constructing positive-measure open boxes on
the identity simplex where `angelescoChordIntegrand` is uniformly bounded below, summing the
non-negative chord-modulus simplex integrals across all block permutations yields an explicit
non-vanishing phase-factored formula for `(momentMatrix t₀ μ n).det`, establishing
`IsPhiNormal t₀ μ n` for every multi-index `n : Fin r → ℕ` of an ordered Angelesco system without
an upper-endpoint atom on the last measure, and hence the existence of a universal branch cut
`t₀ : ℝ` making every `n : Fin r → ℕ` `φ`-normal for any Angelesco system without atoms at shared
support points (in particular whenever the measure supports are pairwise disjoint). Normalized
continuous arc-length probability measures `circleArcMeasure` provide concrete non-degenerate
intended-domain witnesses.

## Main declarations

* Positive simplex boxes and strict positivity: `exists_pos_box_on_simplex`,
  `setIntegral_angelescoChordIntegrand_pos`, `det_momentMatrix_angelesco_eq`,
  `det_momentMatrix_angelesco_ne_zero`.
* Normality of Angelesco systems: `isPhiNormal_of_isOrderedAngelescoSystem`,
  `exists_branch_isPhiNormal_of_isAngelescoSystem`,
  `exists_branch_isPhiNormal_of_pairwiseDisjoint_support`.
* Continuous arc-length probability measures and intended-domain witness: `circleArcMeasure`,
  `isProbabilityMeasure_circleArcMeasure`, `support_circleArcMeasure_eq`,
  `circleArcMeasure_singleton_eq_zero`, `exists_nondegenerate_angelescoSystem`.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Section 1 line 295 and Section
`\label{ss:Angelesco}`, lines 867–942):
* `\label{eq:int}` positivity and permutation summation (lines 926–941):
  `exists_pos_box_on_simplex`, `setIntegral_angelescoChordIntegrand_pos`,
  `det_momentMatrix_angelesco_eq`, `det_momentMatrix_angelesco_ne_zero`.
* `\label{thm:Angelesco}` (lines 881–884) and Introduction main result (line 295):
  `isPhiNormal_of_isOrderedAngelescoSystem`, `exists_branch_isPhiNormal_of_isAngelescoSystem`,
  `exists_branch_isPhiNormal_of_pairwiseDisjoint_support`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Positive Simplex Boxes and Strict Positivity -/

private lemma exists_strictMono_support_points_avoid {t₀ : ℝ} (μ : Measure Circle)
    (hinf : μ.support.Infinite) {a b : ℝ}
    (hta : t₀ ≤ a) (hb : b ≤ t₀ + 2 * π) (hsupp : μ.support ⊆ Circle.exp '' Set.Icc a b)
    (m : ℕ) :
    ∃ (x : Fin m → Circle) (θ : Fin m → ℝ),
      (∀ i : Fin m, x i ∈ μ.support ∧ x i = Circle.exp (θ i) ∧
        t₀ < θ i ∧ θ i < t₀ + 2 * π ∧ a < θ i ∧ θ i < b) ∧
      StrictMono θ := by
  classical
  let bad : Set Circle := {Circle.exp t₀, Circle.exp a, Circle.exp b}
  have hS : (μ.support \ bad).Infinite := hinf.sdiff (Set.toFinite bad)
  have hsub_fin : ∀ T : Finset Circle, ∃ y ∈ μ.support \ bad, y ∉ T := by
    intro T
    by_contra h
    push Not at h
    exact hS (T.finite_toSet.subset h)
  have hbuild : ∀ k : ℕ, ∃ f : Fin k → Circle,
      Function.Injective f ∧ ∀ i : Fin k, f i ∈ μ.support \ bad := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨f, hf_inj, hf_mem⟩ := ih
      obtain ⟨y, hy_mem, hy_not⟩ := hsub_fin (Finset.univ.image f)
      refine ⟨Fin.snoc f y, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => rfl
          | cast j' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hy_not (Finset.mem_image.2 ⟨j', Finset.mem_univ _, hij.symm⟩)).elim
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hy_not (Finset.mem_image.2 ⟨i', Finset.mem_univ _, hij⟩)).elim
          | cast j' =>
            simp only [Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hf_inj hij)
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using hy_mem
        | cast i' => simpa using hf_mem i'
  obtain ⟨f, hf_inj, hf_mem⟩ := hbuild m
  let α : Fin m → ℝ := fun i ↦ branchArg t₀ (f i : ℂ)
  have hα_inj : Function.Injective α := by
    intro i j hij
    apply hf_inj
    have he := congrArg Circle.exp hij
    simpa [α, circleExp_branchArg] using he
  let σ : Equiv.Perm (Fin m) := Tuple.sort α
  let x : Fin m → Circle := f ∘ σ
  let θ : Fin m → ℝ := α ∘ σ
  refine ⟨x, θ, fun i ↦ ?_, ?_⟩
  · have hmem_supp : x i ∈ μ.support := (hf_mem (σ i)).1
    have hnot_bad : x i ∉ bad := (hf_mem (σ i)).2
    have hne_t₀ : x i ≠ Circle.exp t₀ := fun h ↦ hnot_bad (by simp [bad, h])
    have hne_a : x i ≠ Circle.exp a := fun h ↦ hnot_bad (by simp [bad, h])
    have hne_b : x i ≠ Circle.exp b := fun h ↦ hnot_bad (by simp [bad, h])
    have hmem_arc : x i ∈ Circle.exp '' Set.Icc a b := hsupp hmem_supp
    have hIcc := branchArg_mem_Icc_of_mem_circleExp_Icc_ne hta hb hmem_arc hne_t₀
    have ha_lt : a < θ i := lt_of_le_of_ne hIcc.1.1 fun h_eq ↦ hne_a (by
      have heq : branchArg t₀ (x i : ℂ) = a := h_eq.symm
      rw [← heq, circleExp_branchArg])
    have hb_lt : θ i < b := lt_of_le_of_ne hIcc.1.2 fun h_eq ↦ hne_b (by
      have heq : branchArg t₀ (x i : ℂ) = b := h_eq
      rw [← heq, circleExp_branchArg])
    refine ⟨hmem_supp, (circleExp_branchArg t₀ (x i)).symm, hta.trans_lt ha_lt, hIcc.2, ha_lt,
      hb_lt⟩
  · exact (Tuple.monotone_sort α).strictMono_of_injective (hα_inj.comp σ.injective)

/-- Given infinite-support measures `μ j` supported on ordered closed arcs `Γ j = exp([a j, b j])`,
there exist `δ > 0` and open neighborhoods `U j s` of positive `μ j`-measure whose product box lies
inside the identity simplex `angelescoSimplexRegion t₀ Γ (fun j ↦ 1)` with `δ ≤` the chord
integrand everywhere on the box. -/
theorem exists_pos_box_on_simplex {t₀ : ℝ} {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (a b : Fin r → ℝ) (Γ : Fin r → Set Circle)
    (hinf : ∀ j : Fin r, (μ j).support.Infinite)
    (hab : ∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π)
    (hchain : ∀ j k : Fin r, j < k → b j ≤ a k)
    (hΓ : ∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j))
    (hsupp : ∀ j : Fin r, (μ j).support ⊆ Γ j) :
    ∃ (δ : ℝ) (U : ∀ j : Fin r, Fin (n j) → Set Circle),
      0 < δ ∧
      (∀ j s, IsOpen (U j s) ∧ 0 < μ j (U j s)) ∧
      (∀ z : ∀ j : Fin r, Fin (n j) → Circle,
        (∀ j s, z j s ∈ U j s) →
        z ∈ angelescoSimplexRegion t₀ Γ (fun j ↦ Equiv.refl (Fin (n j))) ∧
          δ ≤ angelescoChordIntegrand z) := by
  have hpts (j : Fin r) := exists_strictMono_support_points_avoid (μ j) (hinf j)
    (hab j).1 (hab j).2.2 (hΓ j ▸ hsupp j) (n j)
  choose x₀ θ₀ hx₀_prop hθ₀_mono using hpts
  let gapSet : Finset ℝ :=
    ({π / 2} : Finset ℝ) ∪
      (Finset.univ.image fun p : Σ j : Fin r, Fin (n j) ↦ (θ₀ p.1 p.2 - a p.1) / 2) ∪
      (Finset.univ.image fun p : Σ j : Fin r, Fin (n j) ↦ (b p.1 - θ₀ p.1 p.2) / 2) ∪
      (Finset.univ.biUnion fun p : Σ j : Fin r, Fin (n j) ↦
        Finset.univ.biUnion fun q : Σ j : Fin r, Fin (n j) ↦
          if θ₀ p.1 p.2 < θ₀ q.1 q.2 then {(θ₀ q.1 q.2 - θ₀ p.1 p.2) / 3} else ∅)
  have hgap_ne : gapSet.Nonempty := by simp [gapSet]
  have hgap_pos : ∀ g ∈ gapSet, 0 < g := by
    intro g hg
    simp only [gapSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
    rcases hg with ((rfl | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, q, hmem⟩
    · positivity
    · linarith [(hx₀_prop p.1 p.2).2.2.2.2.1]
    · linarith [(hx₀_prop p.1 p.2).2.2.2.2.2]
    · split_ifs at hmem with hlt
      · simp only [Finset.mem_singleton] at hmem
        subst hmem; linarith
      · simp at hmem
  let ε : ℝ := gapSet.min' hgap_ne
  have hε_pos : 0 < ε := hgap_pos ε (Finset.min'_mem gapSet hgap_ne)
  have hε_le_pi : ε ≤ π / 2 := Finset.min'_le gapSet (π / 2) (by simp [gapSet])
  have hε_a (j : Fin r) (s : Fin (n j)) : ε ≤ (θ₀ j s - a j) / 2 :=
    Finset.min'_le gapSet _ (by
      simp only [gapSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨⟨j, s⟩, rfl⟩)))
  have hε_b (j : Fin r) (s : Fin (n j)) : ε ≤ (b j - θ₀ j s) / 2 :=
    Finset.min'_le gapSet _ (by
      simp only [gapSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨⟨j, s⟩, rfl⟩))
  have hε_pair (p q : Σ j : Fin r, Fin (n j)) (hlt : θ₀ p.1 p.2 < θ₀ q.1 q.2) :
      ε ≤ (θ₀ q.1 q.2 - θ₀ p.1 p.2) / 3 := by
    refine Finset.min'_le gapSet _ ?_
    simp only [gapSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inr ⟨p, q, by simp [hlt]⟩
  let U : ∀ j : Fin r, Fin (n j) → Set Circle := fun j s ↦
    Circle.exp '' Set.Ioo (θ₀ j s - ε) (θ₀ j s + ε)
  have hU_eq (j : Fin r) (s : Fin (n j)) :
      U j s = (Circle.exp '' Set.Icc (θ₀ j s + ε) (θ₀ j s - ε + 2 * π))ᶜ := by
    rw [TauCeti.compl_circleExp_image_Icc]
    ext z
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ + 2 * π, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, Circle.exp_add_two_pi θ⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ - 2 * π, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
        Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩⟩
  have hU_open (j : Fin r) (s : Fin (n j)) : IsOpen (U j s) := by
    rw [hU_eq]
    exact (TauCeti.isClosed_circleExp_image_Icc _ _).isOpen_compl
  have hx₀_mem_U (j : Fin r) (s : Fin (n j)) : x₀ j s ∈ U j s :=
    ⟨θ₀ j s, ⟨by linarith, by linarith⟩, (hx₀_prop j s).2.1.symm⟩
  have hU_pos (j : Fin r) (s : Fin (n j)) : 0 < μ j (U j s) :=
    (Measure.mem_support_iff_forall (x₀ j s)).1 (hx₀_prop j s).1 (U j s)
      ((hU_open j s).mem_nhds (hx₀_mem_U j s))
  have hz_ang {j : Fin r} {s : Fin (n j)} {w : Circle} (hw : w ∈ U j s) :
      branchArg t₀ (w : ℂ) ∈ Set.Ioo (θ₀ j s - ε) (θ₀ j s + ε) ∧
        w ∈ Γ j ∧ w ≠ Circle.exp t₀ ∧ a j < branchArg t₀ (w : ℂ) ∧
        branchArg t₀ (w : ℂ) < b j := by
    obtain ⟨θ, hθ, rfl⟩ := hw
    have ha_lt : a j < θ := by linarith [hε_a j s, hθ.1, (hx₀_prop j s).2.2.2.2.1]
    have hb_lt : θ < b j := by linarith [hε_b j s, hθ.2, (hx₀_prop j s).2.2.2.2.2]
    have ht_gt : t₀ < θ := (hab j).1.trans_lt ha_lt
    have ht_lt : θ < t₀ + 2 * π := hb_lt.trans_le (hab j).2.2
    have hbr : branchArg t₀ (Circle.exp θ : ℂ) = θ := branchArg_circleExp ⟨ht_gt.le, ht_lt⟩
    rw [hbr]
    refine ⟨hθ, ?_, ?_, ha_lt, hb_lt⟩
    · rw [hΓ j]; exact ⟨θ, ⟨ha_lt.le, hb_lt.le⟩, rfl⟩
    · intro heq
      have hinj : Set.InjOn Circle.exp (Set.Ioc t₀ (t₀ + 2 * π)) :=
        Circle.exp_injOn_Ioc (by simp)
      have h1 : θ ∈ Set.Ioc t₀ (t₀ + 2 * π) := ⟨ht_gt, ht_lt.le⟩
      have h2 : t₀ + 2 * π ∈ Set.Ioc t₀ (t₀ + 2 * π) := ⟨by linarith [Real.two_pi_pos], le_rfl⟩
      have heq' : Circle.exp θ = Circle.exp (t₀ + 2 * π) := by
        rw [Circle.exp_add_two_pi]; exact heq
      linarith [hinj h1 h2 heq']
  have hθ_lt_of_lt {p q : Σ j : Fin r, Fin (n j)}
      (h : p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 : ℕ) < (q.2 : ℕ))) :
      θ₀ p.1 p.2 < θ₀ q.1 q.2 := by
    rcases h with hblk | ⟨hblk, hidx⟩
    · exact (hx₀_prop p.1 p.2).2.2.2.2.2.trans_le
        ((hchain p.1 q.1 hblk).trans (hx₀_prop q.1 q.2).2.2.2.2.1.le)
    · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      dsimp only at hblk hidx ⊢
      subst hblk
      exact hθ₀_mono p1 (Fin.lt_def.2 hidx)
  let c : ℝ := 2 * Real.sin (ε / 2)
  have hc_pos : 0 < c := by
    have hsin : 0 < Real.sin (ε / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    positivity
  let δ : ℝ :=
    (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, c ^ (n j * n k)) *
      (∏ j : Fin r, (c ^ (n j * (n j - 1) / 2)) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, U, hδ_pos, fun j s ↦ ⟨hU_open j s, hU_pos j s⟩, fun z hzU ↦ ?_⟩
  have hz_mono (j : Fin r) : StrictMono (fun s : Fin (n j) ↦ branchArg t₀ (z j s : ℂ)) := by
    intro a₁ a₂ ha
    have hgap := hε_pair ⟨j, a₁⟩ ⟨j, a₂⟩ (hθ₀_mono j ha)
    have ha₁ := (hz_ang (hzU j a₁)).1
    have ha₂ := (hz_ang (hzU j a₂)).1
    linarith [ha₁.2, ha₂.1]
  have hsimplex : z ∈ angelescoSimplexRegion t₀ Γ (fun j ↦ Equiv.refl (Fin (n j))) :=
    ⟨fun j s ↦ ⟨(hz_ang (hzU j s)).2.1, fun _ ↦ (hz_ang (hzU j s)).2.2.1⟩, hz_mono⟩
  have hpair_dist {j k : Fin r} {u : Fin (n j)} {v : Fin (n k)}
      (hlt : j < k ∨ (j = k ∧ (u : ℕ) < (v : ℕ))) :
      c ≤ ‖(z k v : ℂ) - (z j u : ℂ)‖ := by
    set α₁ := branchArg t₀ (z j u : ℂ)
    set α₂ := branchArg t₀ (z k v : ℂ)
    have hα₁ := (hz_ang (hzU j u)).1
    have hα₂ := (hz_ang (hzU k v)).1
    have hgap := hε_pair ⟨j, u⟩ ⟨k, v⟩ (hθ_lt_of_lt hlt)
    have hdiff_lo : ε ≤ α₂ - α₁ := by linarith [hα₁.2, hα₂.1]
    have h2_upper : α₂ < t₀ + 2 * π - ε := by
      have h1 := (hz_ang (hzU k v)).1.2
      have h2 := hε_b k v
      have h3 := (hab k).2.2
      have h4 := (hx₀_prop k v).2.2.2.2.2
      linarith
    have h1_lower : t₀ + ε < α₁ := by
      have h1 := (hz_ang (hzU j u)).1.1
      have h2 := hε_a j u
      have h3 := (hab j).1
      have h4 := (hx₀_prop j u).2.2.2.2.1
      linarith
    have hdiff_hi : α₂ - α₁ ≤ 2 * π - 2 * ε := by linarith
    have hdist_eq : ‖(z k v : ℂ) - (z j u : ℂ)‖ = 2 * Real.sin ((α₂ - α₁) / 2) := by
      have hexp₁ : Circle.exp α₁ = z j u := circleExp_branchArg t₀ (z j u)
      have hexp₂ : Circle.exp α₂ = z k v := circleExp_branchArg t₀ (z k v)
      have hsub := TauCeti.dist_circleExp_eq_two_mul_abs_sin α₂ α₁
      have hd : dist (Circle.exp α₂) (Circle.exp α₁) = ‖(z k v : ℂ) - (z j u : ℂ)‖ := by
        rw [hexp₂, hexp₁]
        exact dist_eq_norm (z k v : ℂ) (z j u : ℂ)
      rw [← hd, hsub, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [hdist_eq]
    have hle_sin : Real.sin (ε / 2) ≤ Real.sin ((α₂ - α₁) / 2) := by
      rcases le_total ((α₂ - α₁) / 2) (π / 2) with hpi2 | hpi2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi2 (by linarith)
      · rw [← Real.sin_pi_sub ((α₂ - α₁) / 2)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos])
          (by linarith)
    nlinarith
  have hb_ge (j k : Fin r) (hjk : k ∈ Finset.Ioi j) :
      c ^ (n j * n k) ≤ ‖bipartiteDiffProd (fun b ↦ (z k b : ℂ)) (fun a ↦ (z j a : ℂ))‖ := by
    rw [bipartiteDiffProd_def, norm_prod]
    have hjk_lt : j < k := Finset.mem_Ioi.1 hjk
    calc c ^ (n j * n k)
        = ∏ _ : Fin (n j), ∏ _ : Fin (n k), c := by
          simp [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ ∏ u : Fin (n j), ∏ v : Fin (n k), ‖(z k v : ℂ) - (z j u : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hc_pos.le) fun _ _ ↦
            Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun _ _ ↦ hpair_dist (Or.inl hjk_lt)
      _ = ∏ u : Fin (n j), ‖∏ v : Fin (n k), ((z k v : ℂ) - (z j u : ℂ))‖ :=
          Finset.prod_congr rfl fun _ _ ↦ (norm_prod _ _).symm
  have hv_ge (j : Fin r) :
      c ^ (n j * (n j - 1) / 2) ≤ ‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ := by
    rw [vandermondeDiffProd_def, norm_prod]
    calc c ^ (n j * (n j - 1) / 2)
        = ∏ u : Fin (n j), ∏ _ ∈ Finset.Ioi u, c := by
          simp_rw [Finset.prod_const]
          rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
      _ ≤ ∏ u : Fin (n j), ∏ v ∈ Finset.Ioi u, ‖(z j v : ℂ) - (z j u : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hc_pos.le) fun _ _ ↦
            Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) fun _ hv ↦
              hpair_dist (Or.inr ⟨rfl, Fin.lt_def.1 (Finset.mem_Ioi.1 hv)⟩)
      _ = ∏ u : Fin (n j), ‖∏ v ∈ Finset.Ioi u, ((z j v : ℂ) - (z j u : ℂ))‖ :=
          Finset.prod_congr rfl fun _ _ ↦ (norm_prod _ _).symm
  refine ⟨hsimplex, ?_⟩
  rw [angelescoChordIntegrand_def]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun j _ ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ hb_ge j k hk)
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      pow_le_pow_left₀ (by positivity) (hv_ge j) 2)
    (by positivity) (by positivity)

private lemma ae_mem_support_and_ne_of_no_atom {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsProbabilityMeasure (μ j)] (n : Fin r → ℕ) (t₀ : ℝ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0) :
    ∀ᵐ z : ∀ j : Fin r, Fin (n j) → Circle
        ∂(Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j),
      ∀ (j : Fin r) (s : Fin (n j)),
        z j s ∈ (μ j).support ∧ ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀) := by
  let ν : Measure (∀ j : Fin r, Fin (n j) → Circle) :=
    Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j
  have hblock (j : Fin r) (s : Fin (n j)) :
      ∀ᵐ z : ∀ l : Fin r, Fin (n l) → Circle ∂ν,
        z j s ∈ (μ j).support ∧ ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀) := by
    have hcoord_supp : ∀ᵐ x : Circle ∂(μ j), x ∈ (μ j).support := Measure.support_mem_ae
    have hcoord_ne : ∀ᵐ x : Circle ∂(μ j), (j : ℕ) + 1 = r → x ≠ Circle.exp t₀ := by
      by_cases hj : (j : ℕ) + 1 = r
      · have hr_pos : 0 < r := by
          have : 0 < (j : ℕ) + 1 := Nat.succ_pos _
          rw [hj] at this; exact this
        have hj_eq : j = ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ := by
          ext; exact show (j : ℕ) = r - 1 by omega
        have hzero : μ j {Circle.exp t₀} = 0 := by
          rw [hj_eq]; exact hno_atom hr_pos
        rw [ae_iff]
        simpa [hj, Set.ofPred_eq_eq_singleton] using hzero
      · exact Filter.Eventually.of_forall fun _ h ↦ (hj h).elim
    have hboth : ∀ᵐ x : Circle ∂(μ j),
        x ∈ (μ j).support ∧ ((j : ℕ) + 1 = r → x ≠ Circle.exp t₀) :=
      hcoord_supp.and hcoord_ne
    have hq₁ : MeasurePreserving (Function.eval j) ν
        (Measure.pi fun _ : Fin (n j) ↦ μ j) :=
      MeasureTheory.measurePreserving_eval
        (μ := fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j) j
    have hq₂ : MeasurePreserving (Function.eval s)
        (Measure.pi fun _ : Fin (n j) ↦ μ j) (μ j) :=
      MeasureTheory.measurePreserving_eval (μ := fun _ : Fin (n j) ↦ μ j) s
    exact (hq₂.comp hq₁).quasiMeasurePreserving.ae hboth
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  exact hblock j

private lemma union_simplex_ae_eq_zero_outside {t₀ : ℝ} {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsProbabilityMeasure (μ j)] (n : Fin r → ℕ)
    {Γ : Fin r → Set Circle} (hsupp : ∀ j : Fin r, (μ j).support ⊆ Γ j)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0) :
    ∀ᵐ z : ∀ j : Fin r, Fin (n j) → Circle
        ∂(Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j),
      z ∉ (⋃ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)), angelescoSimplexRegion t₀ Γ σ) →
        centeredVandermonde (branchSqrt t₀) (multiIndexNorm n)
            (fun p ↦ (z ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2 : ℂ)) *
          (∏ j : Fin r, centeredVandermonde (branchSqrt t₀) (n j) (fun s ↦ (z j s : ℂ))) = 0 := by
  refine (ae_mem_support_and_ne_of_no_atom μ n t₀ hno_atom).mono fun z hz hnot ↦ ?_
  have hzΓ : ∀ (j : Fin r) (s : Fin (n j)),
      z j s ∈ Γ j ∧ ((j : ℕ) + 1 = r → z j s ≠ Circle.exp t₀) := fun j s ↦
    ⟨hsupp j (hz j s).1, (hz j s).2⟩
  have hcoll :
      ∃ j : Fin r, ¬ Function.Injective (fun s : Fin (n j) ↦ branchArg t₀ (z j s : ℂ)) := by
    by_contra hinj_all
    push Not at hinj_all
    let σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)) :=
      fun j ↦ Tuple.sort (fun s ↦ branchArg t₀ (z j s : ℂ))
    apply hnot
    refine Set.mem_iUnion.2 ⟨σ, hzΓ, fun j ↦ ?_⟩
    have hmono : Monotone (fun s ↦ branchArg t₀ (z j (σ j s) : ℂ)) :=
      Tuple.monotone_sort (fun s ↦ branchArg t₀ (z j s : ℂ))
    exact hmono.strictMono_of_injective ((hinj_all j).comp (σ j).injective)
  obtain ⟨j₀, hj₀⟩ := hcoll
  simp only [Function.Injective, not_forall] at hj₀
  obtain ⟨a, b, hab_arg, hab_ne⟩ := hj₀
  have hzb : (z j₀ a : ℂ) = (z j₀ b : ℂ) := by
    have he := congrArg Circle.exp hab_arg
    rw [circleExp_branchArg, circleExp_branchArg] at he
    exact congrArg (fun u : Circle ↦ (u : ℂ)) he
  have hvan0 : centeredVandermonde (branchSqrt t₀) (n j₀) (fun s ↦ (z j₀ s : ℂ)) = 0 := by
    rw [centeredVandermonde_def]
    exact Matrix.det_zero_of_row_eq hab_ne (funext fun k ↦ by
      simp [centeredVandermondeMatrix_apply, hzb])
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hvan0, mul_zero]

/-- Strict positivity of the total chord-modulus integral across all simplex permutations `σ` when
each probability measure `μ j` has infinite support inside its ordered closed arc `Γ j`. -/
theorem setIntegral_angelescoChordIntegrand_pos {t₀ : ℝ} {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsProbabilityMeasure (μ j)] (n : Fin r → ℕ)
    (a b : Fin r → ℝ) (Γ : Fin r → Set Circle)
    (hinf : ∀ j : Fin r, (μ j).support.Infinite)
    (hab : ∀ j : Fin r, t₀ ≤ a j ∧ a j ≤ b j ∧ b j ≤ t₀ + 2 * π)
    (hchain : ∀ j k : Fin r, j < k → b j ≤ a k)
    (hΓ : ∀ j : Fin r, Γ j = Circle.exp '' Set.Icc (a j) (b j))
    (hsupp : ∀ j : Fin r, (μ j).support ⊆ Γ j) :
    0 < ∑ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)),
      ∫ z in angelescoSimplexRegion t₀ Γ σ, angelescoChordIntegrand z
        ∂(Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j) := by
  let ν : Measure (∀ j : Fin r, Fin (n j) → Circle) :=
    Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j
  have hnonneg (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
      0 ≤ ∫ z in angelescoSimplexRegion t₀ Γ σ, angelescoChordIntegrand z ∂ν := by
    refine setIntegral_nonneg (measurableSet_angelescoSimplexRegion t₀ (fun j ↦ ?_) σ)
      fun z _ ↦ angelescoChordIntegrand_nonneg z
    rw [hΓ j]; exact (TauCeti.isClosed_circleExp_image_Icc (a j) (b j)).measurableSet
  let σ₀ : ∀ j : Fin r, Equiv.Perm (Fin (n j)) := fun j ↦ Equiv.refl (Fin (n j))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ ↦ hnonneg σ) (Finset.mem_univ σ₀))
  obtain ⟨δ, U, hδ_pos, hU_prop, hU_box⟩ :=
    exists_pos_box_on_simplex μ n a b Γ hinf hab hchain hΓ hsupp
  let B : Set (∀ j : Fin r, Fin (n j) → Circle) :=
    Set.univ.pi fun j ↦ Set.univ.pi fun s ↦ U j s
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun j ↦ MeasurableSet.univ_pi fun s ↦ (hU_prop j s).1.measurableSet
  have hB_sub : B ⊆ angelescoSimplexRegion t₀ Γ σ₀ := fun z hz ↦
    (hU_box z (fun j s ↦ (hz j (Set.mem_univ _)) s (Set.mem_univ _))).1
  have hB_pos : 0 < ν B := by
    dsimp only [ν, B]
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
    intro s _
    exact (hU_prop j s).2.ne'
  have hB_ne_top : ν B ≠ ⊤ := measure_ne_top ν B
  have hint_ch : IntegrableOn angelescoChordIntegrand (angelescoSimplexRegion t₀ Γ σ₀) ν := by
    have hintC : Integrable (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦
        (angelescoChordIntegrand z : ℂ).re) ν := (integrable_angelescoChordIntegrand μ n).re
    have heq : (fun z : ∀ j : Fin r, Fin (n j) → Circle ↦ (angelescoChordIntegrand z : ℂ).re) =
        angelescoChordIntegrand := rfl
    rw [heq] at hintC
    exact hintC.integrableOn
  have hmono_int : ∫ z in B, angelescoChordIntegrand z ∂ν ≤
      ∫ z in angelescoSimplexRegion t₀ Γ σ₀, angelescoChordIntegrand z ∂ν :=
    setIntegral_mono_set hint_ch (Filter.Eventually.of_forall angelescoChordIntegrand_nonneg)
      hB_sub.eventuallySubset
  have hlow_int : δ * (ν B).toReal ≤ ∫ z in B, angelescoChordIntegrand z ∂ν := by
    have hconst : ∫ _ in B, δ ∂ν = δ * (ν B).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (C := δ) (hs := hB_ne_top))
      (hint_ch.mono_set hB_sub) hB_meas fun z hz ↦ ?_
    exact (hU_box z (fun j s ↦ (hz j (Set.mem_univ _)) s (Set.mem_univ _))).2
  have hreal_pos : 0 < (ν B).toReal := ENNReal.toReal_pos hB_pos.ne' hB_ne_top
  exact lt_of_lt_of_le (mul_pos hδ_pos hreal_pos) (hlow_int.trans hmono_int)

/-! ### Section 2: Moment Determinant Formula and Normality of Angelesco Systems -/

/-- Phase-factored positive chord-modulus determinant representation for an ordered Angelesco
system without an atom at `Circle.exp t₀` on the last measure. -/
theorem det_momentMatrix_angelesco_eq {t₀ : ℝ} {r : ℕ} {μ : Fin r → Measure Circle}
    (hμ : IsOrderedAngelescoSystem t₀ μ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0)
    (n : Fin r → ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (momentMatrix t₀ μ n).det =
        ((-1 : ℂ) ^ angelescoSignExp n) * (Complex.I ^ angelescoPhaseExp n) *
          (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹ * (C : ℂ) := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  have hinf : ∀ j : Fin r, (μ j).support.Infinite := hμ.2.1
  obtain ⟨a, b, Γ, hab, hchain, hinf_len, hΓ, hsupp⟩ := hμ.exists_ordered_Icc
  let ν : Measure (∀ j : Fin r, Fin (n j) → Circle) :=
    Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j
  let U : Set (∀ j : Fin r, Fin (n j) → Circle) :=
    ⋃ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)), angelescoSimplexRegion t₀ Γ σ
  have hm_σ (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
      MeasurableSet (angelescoSimplexRegion t₀ Γ σ) := by
    refine measurableSet_angelescoSimplexRegion t₀ (fun j ↦ ?_) σ
    rw [hΓ j]
    exact (TauCeti.isClosed_circleExp_image_Icc (a j) (b j)).measurableSet
  have hm_U : MeasurableSet U := MeasurableSet.iUnion hm_σ
  let F : (∀ j : Fin r, Fin (n j) → Circle) → ℂ := fun z ↦
    centeredVandermonde (branchSqrt t₀) (multiIndexNorm n)
        (fun p ↦ (z ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2 : ℂ)) *
      (∏ j : Fin r, centeredVandermonde (branchSqrt t₀) (n j) (fun s ↦ (z j s : ℂ)))
  have hint_F : Integrable F ν :=
    (integrable_centeredVandermonde_prod μ n (fun _ ↦ branchSqrt t₀)
      (fun _ ↦ measurable_branchSqrt t₀) (fun _ z ↦ norm_branchSqrt_circle t₀ z)).congr
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [F]
        refine congrArg (· * ∏ j : Fin r, centeredVandermonde (branchSqrt t₀) (n j)
          (fun s ↦ (z j s : ℂ))) ?_
        rw [centeredVandermonde_def]
        exact congrArg Matrix.det rfl)
  have hsplit_U : ∫ z, F z ∂ν = ∫ z in U, F z ∂ν := by
    have hcomp : ∫ z in Uᶜ, F z ∂ν = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hae := union_simplex_ae_eq_zero_outside μ n hsupp hno_atom
      exact hae.mono fun z hz hzc ↦ hz hzc
    rw [← integral_add_compl hm_U hint_F, hcomp, add_zero]
  have hsum_U : ∫ z in U, F z ∂ν =
      ∑ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)),
        ∫ z in angelescoSimplexRegion t₀ Γ σ, F z ∂ν := by
    rw [show U = ⋃ σ ∈ (Finset.univ : Finset (∀ j : Fin r, Equiv.Perm (Fin (n j)))),
        angelescoSimplexRegion t₀ Γ σ by simp [U]]
    exact integral_biUnion_finset Finset.univ (fun σ _ ↦ hm_σ σ)
      (fun σ₁ _ σ₂ _ hne ↦ pairwiseDisjoint_angelescoSimplexRegion t₀ Γ hne)
      fun σ _ ↦ hint_F.integrableOn
  have hterm (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
      ∫ z in angelescoSimplexRegion t₀ Γ σ, F z ∂ν =
        Complex.I ^ angelescoPhaseExp n *
          ((∫ z in angelescoSimplexRegion t₀ Γ σ, angelescoChordIntegrand z ∂ν : ℝ) : ℂ) := by
    rw [setIntegral_angelescoSimplexRegion_eq μ n hab hchain hinf_len hΓ σ,
      integral_complex_ofReal]
  let C : ℝ := ∑ σ : ∀ j : Fin r, Equiv.Perm (Fin (n j)),
    ∫ z in angelescoSimplexRegion t₀ Γ σ, angelescoChordIntegrand z ∂ν
  have hC_pos : 0 < C :=
    setIntegral_angelescoChordIntegrand_pos μ n a b Γ hinf hab hchain hΓ hsupp
  refine ⟨C, hC_pos, ?_⟩
  rw [det_momentMatrix_eq t₀ μ n, hsplit_U, hsum_U]
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast [C]
  ring

/-- Every multi-index `n : Fin r → ℕ` has nonzero moment determinant `(momentMatrix t₀ μ n).det ≠ 0`
for an ordered Angelesco system whose last measure has no atom at `Circle.exp t₀`. -/
theorem det_momentMatrix_angelesco_ne_zero {t₀ : ℝ} {r : ℕ} {μ : Fin r → Measure Circle}
    (hμ : IsOrderedAngelescoSystem t₀ μ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0)
    (n : Fin r → ℕ) :
    (momentMatrix t₀ μ n).det ≠ 0 := by
  obtain ⟨C, hC_pos, hdet⟩ := det_momentMatrix_angelesco_eq hμ hno_atom n
  rw [hdet]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact pow_ne_zero _ (by norm_num)
  · exact pow_ne_zero _ Complex.I_ne_zero
  · exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ ↦
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n j)))
  · exact Complex.ofReal_ne_zero.2 hC_pos.ne'

/-- Every multi-index `n : Fin r → ℕ` is `φ`-normal with respect to `[t₀, t₀ + 2π)` for any ordered
Angelesco system `μ` whose last measure has zero mass at `Circle.exp t₀`. -/
theorem isPhiNormal_of_isOrderedAngelescoSystem {t₀ : ℝ} {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsOrderedAngelescoSystem t₀ μ)
    (hno_atom : ∀ h : 0 < r, μ ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp t₀} = 0)
    (n : Fin r → ℕ) :
    IsPhiNormal t₀ μ n := by
  let _ : ∀ j, IsProbabilityMeasure (μ j) := hμ.1
  exact (isPhiNormal_iff_det_momentMatrix_ne_zero t₀ μ n).2
    (det_momentMatrix_angelesco_ne_zero hμ hno_atom n)

/-- For any Angelesco system `μ : Fin r → Measure Circle` on the unit circle without point masses
at shared support points `(μ j).support ∩ (μ k).support` (`j ≠ k`), there exists a branch cut angle
`t₀ : ℝ` such that every multi-index `n : Fin r → ℕ` is `φ`-normal with respect to `μ`. -/
theorem exists_branch_isPhiNormal_of_isAngelescoSystem {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsAngelescoSystem μ)
    (hno_shared_atom : ∀ j k : Fin r, j ≠ k →
      ∀ z ∈ (μ j).support ∩ (μ k).support, μ k {z} = 0) :
    ∃ t₀ : ℝ, ∀ n : Fin r → ℕ, IsPhiNormal t₀ μ n := by
  obtain ⟨t₀, σ, hord, hno_atom⟩ :=
    hμ.exists_perm_isOrderedAngelescoSystem_of_no_shared_atom hno_shared_atom
  refine ⟨t₀, fun n ↦ ?_⟩
  exact (isPhiNormal_comp_perm_iff t₀ μ n σ).1
    (isPhiNormal_of_isOrderedAngelescoSystem hord hno_atom (n ∘ σ))

/-- Every Angelesco system `μ : Fin r → Measure Circle` with pairwise disjoint topological supports
admits a branch cut angle `t₀ : ℝ` for which every multi-index `n : Fin r → ℕ` is `φ`-normal. -/
theorem exists_branch_isPhiNormal_of_pairwiseDisjoint_support {r : ℕ}
    {μ : Fin r → Measure Circle} (hμ : IsAngelescoSystem μ)
    (hdisj : Pairwise (fun j k ↦ Disjoint (μ j).support (μ k).support)) :
    ∃ t₀ : ℝ, ∀ n : Fin r → ℕ, IsPhiNormal t₀ μ n :=
  exists_branch_isPhiNormal_of_isAngelescoSystem hμ fun _ _ hjk _ hz ↦
    (Set.disjoint_left.1 (hdisj hjk) hz.1 hz.2).elim

/-! ### Section 3: Continuous Arc-Length Probability Measures and Intended-Domain Witness -/

/-- Normalized arc-length probability measure on a positive-length closed arc
`Circle.exp '' Set.Icc a b` (`a < b`). -/
def circleArcMeasure (a b : ℝ) : Measure Circle :=
  (ENNReal.ofReal (b - a)⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc a b))).map Circle.exp

theorem circleArcMeasure_def (a b : ℝ) :
    circleArcMeasure a b =
      (ENNReal.ofReal (b - a)⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc a b))).map Circle.exp :=
  rfl

/-- `circleArcMeasure a b` is a probability measure whenever `a < b`. -/
theorem isProbabilityMeasure_circleArcMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (circleArcMeasure a b) := by
  refine ⟨?_⟩
  rw [circleArcMeasure_def, Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.2 (sub_pos.2 hab).le),
    inv_mul_cancel₀ (sub_ne_zero.2 hab.ne'), ENNReal.ofReal_one]

/-- The topological support of `circleArcMeasure a b` (`a < b`) is `Circle.exp '' Set.Icc a b`. -/
theorem support_circleArcMeasure_eq {a b : ℝ} (hab : a < b) :
    (circleArcMeasure a b).support = Circle.exp '' Set.Icc a b := by
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed (TauCeti.isClosed_circleExp_image_Icc a b) ?_
    rw [mem_ae_iff, circleArcMeasure_def,
      Measure.map_apply Circle.exp.continuous.measurable
        (TauCeti.isClosed_circleExp_image_Icc a b).isOpen_compl.measurableSet]
    have hdisj : (Circle.exp ⁻¹' (Circle.exp '' Set.Icc a b)ᶜ) ∩ Set.Icc a b = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_image,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hx
      exact hnot ⟨x, hx, rfl⟩
    rw [smul_apply, smul_eq_mul,
      (Measure.restrict_apply_eq_zero' measurableSet_Icc.nullMeasurableSet).2, mul_zero]
    rw [hdisj, measure_empty]
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hθV⟩ := mem_nhds_iff.1
      (Circle.exp.continuous.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hU))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.1 hVopen θ hθV
    have hpos_len : 0 < volume (Set.Icc a b ∩ Metric.ball θ δ) := by
      let u := max a (θ - δ / 2)
      let v := min b (θ + δ / 2)
      have huv : u < v := by
        simp only [u, v, max_lt_iff, lt_min_iff]
        refine ⟨⟨hab, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hθ.1, hθ.2]
      have hsub : Set.Icc u v ⊆ Set.Icc a b ∩ Metric.ball θ δ := by
        intro t ht
        refine ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 := (le_max_right a (θ - δ / 2)).trans ht.1
        have h2 := ht.2.trans (min_le_right b (θ + δ / 2))
        constructor <;> linarith
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.ofReal_pos]
      exact sub_pos.2 huv
    have hpre_sub : Set.Icc a b ∩ Metric.ball θ δ ⊆ Circle.exp ⁻¹' interior U ∩ Set.Icc a b := by
      rintro t ⟨htI, htB⟩
      exact ⟨hVU (hball htB), htI⟩
    have hmeasU : MeasurableSet (interior U) := isOpen_interior.measurableSet
    have hpos_int : 0 < (circleArcMeasure a b) (interior U) := by
      rw [circleArcMeasure_def, Measure.map_apply Circle.exp.continuous.measurable hmeasU,
        smul_apply, smul_eq_mul,
        Measure.restrict_apply (Circle.exp.continuous.measurable hmeasU)]
      have hinv_pos : 0 < ENNReal.ofReal (b - a)⁻¹ :=
        ENNReal.ofReal_pos.2 (inv_pos.2 (sub_pos.2 hab))
      exact ENNReal.mul_pos hinv_pos.ne'
        (lt_of_lt_of_le hpos_len (measure_mono hpre_sub)).ne'
    exact lt_of_lt_of_le hpos_int (measure_mono interior_subset)

/-- Every positive-length closed arc `Circle.exp '' Set.Icc a b` (`a < b`) is infinite. -/
theorem circleExp_image_Icc_infinite_of_lt {a b : ℝ} (hab : a < b) :
    (Circle.exp '' Set.Icc a b).Infinite := by
  set b' : ℝ := min b (a + π)
  have hab' : a < b' := lt_min hab (by linarith [Real.pi_pos])
  have hinj_seq : Function.Injective (fun m : ℕ ↦ a + (b' - a) / ((m : ℝ) + 2)) := by
    intro m₁ m₂ h
    have hsub : b' - a ≠ 0 := sub_ne_zero.2 hab'.ne'
    have h1 := add_left_cancel h
    have h2 : (((m₁ : ℝ) + 2)⁻¹ : ℝ) = (((m₂ : ℝ) + 2)⁻¹ : ℝ) :=
      mul_left_cancel₀ hsub (by simpa only [div_eq_mul_inv] using h1)
    exact Nat.cast_injective (add_right_cancel (inv_inj.1 h2))
  have hIcc_inf : (Set.Icc a b').Infinite := by
    refine (Set.infinite_range_of_injective hinj_seq).mono ?_
    rintro _ ⟨m, rfl⟩
    have hpos : (0 : ℝ) < (b' - a) / ((m : ℝ) + 2) := div_pos (sub_pos.2 hab') (by positivity)
    have hle : (b' - a) / ((m : ℝ) + 2) ≤ b' - a :=
      div_le_self (sub_pos.2 hab').le (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ⟨by linarith, by linarith⟩
  have hinj : Set.InjOn Circle.exp (Set.Icc a b') :=
    (Circle.exp_injOn_Icc (by linarith [Real.pi_pos])).mono
      (Icc_subset_Icc_right (min_le_right _ _))
  exact (hIcc_inf.image hinj).mono (image_mono (Icc_subset_Icc_right (min_le_left _ _)))

/-- `circleArcMeasure a b` is atomless: every singleton `{z}` in `Circle` has zero measure. -/
theorem circleArcMeasure_singleton_eq_zero (a b : ℝ) (z : Circle) :
    circleArcMeasure a b {z} = 0 := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z
  have hpre : Circle.exp ⁻¹' ({Circle.exp θ₀} : Set Circle) =
      Set.range fun k : ℤ ↦ θ₀ + (k : ℝ) * (2 * π) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Circle.exp_eq_exp, Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  have hvol0 : (volume : Measure ℝ) (Circle.exp ⁻¹' ({Circle.exp θ₀} : Set Circle)) = 0 := by
    rw [hpre]
    exact (Set.countable_range _).measure_zero volume
  rw [circleArcMeasure_def,
    Measure.map_apply Circle.exp.continuous.measurable (MeasurableSet.singleton _),
    smul_apply, smul_eq_mul,
    (Measure.restrict_apply_eq_zero' measurableSet_Icc.nullMeasurableSet).2
      (measure_mono_null Set.inter_subset_left hvol0),
    mul_zero]

/-- Concrete non-degenerate `r = 2` Angelesco system of normalized continuous arc-length probability
measures supported on the disjoint closed arcs `Circle.exp '' [0, π/2]` and
`Circle.exp '' [π, 3π/2]`, satisfying `IsPhiNormal 0 μ n` for every `n : Fin 2 → ℕ`. -/
theorem exists_nondegenerate_angelescoSystem :
    ∃ (μ : Fin 2 → Measure Circle),
      IsOrderedAngelescoSystem 0 μ ∧ IsAngelescoSystem μ ∧
        (∀ h : 0 < 2, μ ⟨2 - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp 0} = 0) ∧
        (∀ n : Fin 2 → ℕ, (momentMatrix 0 μ n).det ≠ 0) ∧
        (∀ n : Fin 2 → ℕ, IsPhiNormal 0 μ n) := by
  let a : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then 0 else π
  let b : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then π / 2 else 3 * π / 2
  let μ : Fin 2 → Measure Circle := fun j ↦ circleArcMeasure (a j) (b j)
  let Γ : Fin 2 → Set Circle := fun j ↦ Circle.exp '' Set.Icc (a j) (b j)
  have hab_lt (j : Fin 2) : a j < b j := by
    fin_cases j <;> dsimp [a, b] <;> linarith [Real.pi_pos]
  have hord_arcs : IsOrderedCircleArcs 0 Γ := by
    refine ⟨a, b, fun j ↦ ?_, fun j k hjk ↦ ?_, fun _ ↦ rfl⟩
    · fin_cases j <;> dsimp [a, b] <;> constructor <;>
        first | linarith [Real.pi_pos] | constructor <;> linarith [Real.pi_pos]
    · fin_cases j <;> fin_cases k
      · exact (lt_irrefl _ hjk).elim
      · dsimp [a, b]; linarith [Real.pi_pos]
      · exfalso; exact absurd hjk (by decide)
      · exact (lt_irrefl _ hjk).elim
  have hord : IsOrderedAngelescoSystem 0 μ := by
    refine ⟨fun j ↦ isProbabilityMeasure_circleArcMeasure (hab_lt j), fun j ↦ ?_, Γ, hord_arcs,
      fun j ↦ ?_⟩
    · rw [support_circleArcMeasure_eq (hab_lt j)]
      exact circleExp_image_Icc_infinite_of_lt (hab_lt j)
    · rw [support_circleArcMeasure_eq (hab_lt j)]
  have hno_atom : ∀ h : 0 < 2, μ ⟨2 - 1, Nat.sub_lt h Nat.one_pos⟩ {Circle.exp 0} = 0 := fun _ ↦
    circleArcMeasure_singleton_eq_zero _ _ _
  exact ⟨μ, hord, hord.isAngelescoSystem, hno_atom,
    fun n ↦ det_momentMatrix_angelesco_ne_zero hord hno_atom n,
    fun n ↦ isPhiNormal_of_isOrderedAngelescoSystem hord hno_atom n⟩

end Papers.arxiv_2410_12094
