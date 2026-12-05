module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Braiman, Anatoliy Malyarenko,
   Yuliya Mishura, Yevheniia Anastasiia Rudyk, "Properties of Shannon and R\'{e}nyi entropies of
   the Poisson distribution as the functions of intensity parameter", arXiv:2403.08805 (v1),
   https://arxiv.org/abs/2403.08805. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.StrictMajorization
public import PaperLib.Order.Monotone.DecreasingRearrangement
public import Papers.arxiv_2403_08805.PoissonEntropy

/-!
# Karamata's Inequality and Poisson Decreasing-Rearrangement Partial Sums (`arXiv:2403.08805`)

Formalization of Appendix A, Lemma 4 (Karamata's inequality for antitone tuples), the decreasing
rearrangement `{q_k(λ)}` of Poisson weights via `Sequence.decRearr`, and Section 3 Lemma 1
(strict decrease of the partial sums `S_n(λ) = ∑_{k=0}^n q_k(λ)` on `(0, ∞)`), following
`Poisson.tex` (`arXiv:2403.08805v1`).

## Main declarations

- `Papers.arxiv_2403_08805.majorizedBy_of_antitone`,
  `Papers.arxiv_2403_08805.karamata_convex`,
  `Papers.arxiv_2403_08805.karamata_concave`.
- `Papers.arxiv_2403_08805.poissonDecRearr`,
  `Papers.arxiv_2403_08805.poissonDecRearr_def`,
  `Papers.arxiv_2403_08805.poissonDecRearr_eq`,
  `Papers.arxiv_2403_08805.poissonDecRearr_of_nonpos`,
  `Papers.arxiv_2403_08805.poissonDecRearr_antitone`,
  `Papers.arxiv_2403_08805.poissonDecRearr_pos`,
  `Papers.arxiv_2403_08805.tendsto_poissonDecRearr_zero`,
  `Papers.arxiv_2403_08805.hasSum_poissonDecRearr`,
  `Papers.arxiv_2403_08805.tsum_rpow_poissonDecRearr`.
- `Papers.arxiv_2403_08805.poissonPartialSum`,
  `Papers.arxiv_2403_08805.poissonPartialSum_def`,
  `Papers.arxiv_2403_08805.poissonWindowSum`,
  `Papers.arxiv_2403_08805.poissonWindowSum_def`,
  `Papers.arxiv_2403_08805.poissonWindowThreshold`,
  `Papers.arxiv_2403_08805.poissonWindowThreshold_def`,
  `Papers.arxiv_2403_08805.poissonWeight_lt_of_lt_of_lam_le`,
  `Papers.arxiv_2403_08805.strictAntiOn_poissonPartialSum`.

## Source correspondence

In `Poisson.tex` (`arXiv:2403.08805v1`):
- Appendix A, Lemma 4: `majorizedBy_of_antitone`, `karamata_convex`,
  `karamata_concave`.
- Section 3 (`{q_k(\lambda)}`, `S_n(\lambda)`): `poissonDecRearr`, `poissonDecRearr_def`,
  `poissonDecRearr_eq`, `poissonDecRearr_of_nonpos`, `poissonDecRearr_antitone`,
  `poissonDecRearr_pos`, `tendsto_poissonDecRearr_zero`, `hasSum_poissonDecRearr`,
  `tsum_rpow_poissonDecRearr`, `poissonPartialSum`, `poissonPartialSum_def`,
  `poissonWindowSum`, `poissonWindowSum_def`.
- Section 3 Lemma 1: `poissonWindowThreshold`,
  `poissonWindowThreshold_def`, `poissonWeight_lt_of_lt_of_lam_le`,
  `strictAntiOn_poissonPartialSum`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08805

open scoped BigOperators
open Filter

/-! ### Appendix A, Lemma 4: Karamata's inequality for antitone tuples -/

/-- Antitone tuples `a, b : Fin n → ℝ` with matching total sum and prefix sums of `b` dominated
by those of `a` satisfy `TauCeti.MajorizedBy b a`. -/
theorem majorizedBy_of_antitone {n : ℕ} {a b : Fin n → ℝ} (ha : Antitone a) (hb : Antitone b)
    (hpref : ∀ i : Fin n, ∑ k ∈ Finset.Iic i, b k ≤ ∑ k ∈ Finset.Iic i, a k)
    (hsum : ∑ k : Fin n, b k = ∑ k : Fin n, a k) :
    TauCeti.MajorizedBy b a := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone hb, TauCeti.decSort_eq_self_of_antitone ha]
  exact ⟨hpref, hsum⟩

/-- Appendix A, Lemma 4 (`\label{lemma A2}`, convex case): if `f` is convex on `I`, `a` and `b`
are antitone `n`-tuples with coordinates of `a` in `I`, `∑_{k ≤ i} b_k ≤ ∑_{k ≤ i} a_k` for
all `i`, and `∑_k b_k = ∑_k a_k`, then `∑_k f (b_k) ≤ ∑_k f (a_k)`. -/
theorem karamata_convex {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    {a b : Fin n → ℝ} (haI : ∀ i, a i ∈ I) (ha : Antitone a) (hb : Antitone b)
    (hpref : ∀ i : Fin n, ∑ k ∈ Finset.Iic i, b k ≤ ∑ k ∈ Finset.Iic i, a k)
    (hsum : ∑ k : Fin n, b k = ∑ k : Fin n, a k) :
    ∑ k : Fin n, f (b k) ≤ ∑ k : Fin n, f (a k) :=
  (majorizedBy_of_antitone ha hb hpref hsum).sum_comp_le_of_convexOn hf haI

/-- Appendix A, Lemma 4 (`\label{lemma A2}`, concave case): if `f` is concave on `I`, `a` and `b`
are antitone `n`-tuples with coordinates of `a` in `I`, `∑_{k ≤ i} b_k ≤ ∑_{k ≤ i} a_k` for
all `i`, and `∑_k b_k = ∑_k a_k`, then `∑_k f (a_k) ≤ ∑_k f (b_k)`. -/
theorem karamata_concave {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f)
    {a b : Fin n → ℝ} (haI : ∀ i, a i ∈ I) (ha : Antitone a) (hb : Antitone b)
    (hpref : ∀ i : Fin n, ∑ k ∈ Finset.Iic i, b k ≤ ∑ k ∈ Finset.Iic i, a k)
    (hsum : ∑ k : Fin n, b k = ∑ k : Fin n, a k) :
    ∑ k : Fin n, f (a k) ≤ ∑ k : Fin n, f (b k) :=
  (majorizedBy_of_antitone ha hb hpref hsum).sum_comp_ge_of_concaveOn hf haI

/-! ### Decreasing rearrangement of Poisson weights and partial sums -/

/-- Decreasing rearrangement `{q_k(lam) : k ≥ 0}` of the Poisson weights `poissonWeight lam`
(totalized to `0` for `lam ≤ 0`). -/
def poissonDecRearr (lam : ℝ) : ℕ → ℝ :=
  if h : 0 < lam then
    Sequence.decRearr (poissonWeight lam) (poissonWeight_pos lam h)
      (tendsto_poissonWeight_zero lam h.le)
  else 0

/-- Definitional unfolding of `poissonDecRearr`. -/
lemma poissonDecRearr_def (lam : ℝ) :
    poissonDecRearr lam =
      if h : 0 < lam then
        Sequence.decRearr (poissonWeight lam) (poissonWeight_pos lam h)
          (tendsto_poissonWeight_zero lam h.le)
      else 0 :=
  rfl

/-- For `0 < lam`, `poissonDecRearr lam` equals `Sequence.decRearr (poissonWeight lam) ...`. -/
theorem poissonDecRearr_eq {lam : ℝ} (hlam : 0 < lam) :
    poissonDecRearr lam =
      Sequence.decRearr (poissonWeight lam) (poissonWeight_pos lam hlam)
        (tendsto_poissonWeight_zero lam hlam.le) := by
  simp only [poissonDecRearr, hlam, ↓reduceDIte]

/-- For `lam ≤ 0`, the totalized decreasing rearrangement `poissonDecRearr lam` vanishes. -/
@[simp, grind =]
theorem poissonDecRearr_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    poissonDecRearr lam = 0 := by
  simp only [poissonDecRearr, not_lt.mpr hlam, ↓reduceDIte]

/-- For `0 < lam`, `poissonDecRearr lam` is antitone (non-increasing) on `ℕ`. -/
theorem poissonDecRearr_antitone {lam : ℝ} (hlam : 0 < lam) :
    Antitone (poissonDecRearr lam) := by
  rw [poissonDecRearr_eq hlam]
  exact Sequence.decRearr_antitone _ _ _

/-- For `0 < lam`, every term `poissonDecRearr lam k` is strictly positive. -/
theorem poissonDecRearr_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < poissonDecRearr lam k := by
  rw [poissonDecRearr_eq hlam]
  exact Sequence.decRearr_pos _ _ _ k

/-- For `0 < lam`, `poissonDecRearr lam k` tends to `0` as `k → ∞`. -/
theorem tendsto_poissonDecRearr_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (poissonDecRearr lam) atTop (nhds 0) := by
  rw [poissonDecRearr_eq hlam]
  exact Sequence.tendsto_decRearr_zero _ _ _

/-- For `0 < lam`, the decreasing rearrangement `poissonDecRearr lam` has sum `1`. -/
theorem hasSum_poissonDecRearr {lam : ℝ} (hlam : 0 < lam) :
    HasSum (poissonDecRearr lam) 1 := by
  rw [poissonDecRearr_eq hlam, Sequence.hasSum_decRearr_iff]
  exact hasSum_poissonWeight lam hlam.le

/-- For `0 < α` and `0 < lam`, `∑' k, (poissonDecRearr lam k) ^ α = poissonPsi α lam`. -/
theorem tsum_rpow_poissonDecRearr {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∑' k : ℕ, (poissonDecRearr lam k) ^ α = poissonPsi α lam := by
  rw [poissonDecRearr_eq hlam, Sequence.tsum_comp_decRearr _ _ _ (fun x : ℝ ↦ x ^ α),
    poissonPsi_eq_tsum_rpow α hα lam hlam]

/-- Partial sum `S_n(lam) = ∑_{k=0}^n q_k(lam)` of the `n + 1` largest Poisson weights. -/
def poissonPartialSum (n : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), poissonDecRearr lam k

/-- Definitional unfolding of `poissonPartialSum`. -/
lemma poissonPartialSum_def (n : ℕ) (lam : ℝ) :
    poissonPartialSum n lam = ∑ k ∈ Finset.range (n + 1), poissonDecRearr lam k := rfl

/-- Consecutive window sum `s_n(m, lam) = ∑_{k=m}^{m+n} p_k(lam)` of Poisson weights. -/
def poissonWindowSum (n m : ℕ) (lam : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc m (m + n), poissonWeight lam k

/-- Definitional unfolding of `poissonWindowSum`. -/
lemma poissonWindowSum_def (n m : ℕ) (lam : ℝ) :
    poissonWindowSum n m lam = ∑ k ∈ Finset.Icc m (m + n), poissonWeight lam k := rfl

/-! ### Section 3, Lemma 1: Strict decrease of `S_n(λ)` -/

private lemma poissonWeight_lt_succ_of_lt {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    (hk : (k : ℝ) + 1 < lam) :
    poissonWeight lam k < poissonWeight lam (k + 1) := by
  rw [poissonWeight_succ]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hratio : 1 < lam / ((k : ℝ) + 1) := (one_lt_div hk1).mpr hk
  simpa using mul_lt_mul_of_pos_right hratio (poissonWeight_pos lam hlam k)

private lemma poissonWeight_succ_lt_of_gt {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    (hk : lam < (k : ℝ) + 1) :
    poissonWeight lam (k + 1) < poissonWeight lam k := by
  rw [poissonWeight_succ]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hratio : lam / ((k : ℝ) + 1) < 1 := (div_lt_one hk1).mpr hk
  simpa using mul_lt_mul_of_pos_right hratio (poissonWeight_pos lam hlam k)

private lemma poissonWeight_lt_of_lt_of_le_lam {lam : ℝ} (hlam : 0 < lam) {i j : ℕ}
    (hij : i < j) (hj : (j : ℝ) < lam) :
    poissonWeight lam i < poissonWeight lam j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_lt : (j : ℝ) + 1 < lam := by simpa [Nat.cast_add, Nat.cast_one] using hj
    have hstep := poissonWeight_lt_succ_of_lt hlam hj_lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · exact (ih hij' (by linarith)).trans hstep
    · exact hstep

/-- Tail strict antitonicity of Poisson weights beyond `lam`: for `0 < lam ≤ i` and `i < j`,
`poissonWeight lam j < poissonWeight lam i`. -/
theorem poissonWeight_lt_of_lt_of_lam_le {lam : ℝ} (hlam : 0 < lam) {i j : ℕ}
    (hij : i < j) (hi : lam ≤ (i : ℝ)) :
    poissonWeight lam j < poissonWeight lam i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hij' | rfl
    · have hj_gt : lam < (j : ℝ) + 1 := by
        have hij_r : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij'
        linarith
      exact (poissonWeight_succ_lt_of_gt hlam hj_gt).trans (ih hij')
    · exact poissonWeight_succ_lt_of_gt hlam (by linarith)

private lemma poissonWeight_strictQuasiconcave {lam : ℝ} (hlam : 0 < lam) {i₁ i₂ i₃ : ℕ}
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    min (poissonWeight lam i₁) (poissonWeight lam i₃) < poissonWeight lam i₂ := by
  rcases lt_or_ge (i₂ : ℝ) lam with hlt | hle
  · exact (min_le_left _ _).trans_lt (poissonWeight_lt_of_lt_of_le_lam hlam h12 hlt)
  · exact (min_le_right _ _).trans_lt (poissonWeight_lt_of_lt_of_lam_le hlam h23 hle)

private lemma exists_poissonPartialSum_eq_windowSum (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ l : ℕ, poissonPartialSum n lam = poissonWindowSum n l lam ∧
      ∀ m : ℕ, poissonWindowSum n m lam ≤ poissonPartialSum n lam := by
  let σ := Sequence.decPerm (poissonWeight lam) (poissonWeight_pos lam hlam)
    (tendsto_poissonWeight_zero lam hlam.le)
  let S : Finset ℕ := (Finset.range (n + 1)).image σ
  have hS_ne : S.Nonempty :=
    ⟨σ 0, Finset.mem_image_of_mem σ (Finset.mem_range.mpr (Nat.zero_lt_succ n))⟩
  let l := S.min' hS_ne
  let u := S.max' hS_ne
  have hS_eq : S = Finset.Icc l u := by
    ext j
    constructor
    · intro hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    · intro hj
      by_contra hjS
      rcases Finset.mem_Icc.mp hj with ⟨hlj, hju⟩
      have hl_ne : l ≠ j := fun h ↦ hjS (h ▸ Finset.min'_mem S hS_ne)
      have hj_ne : j ≠ u := fun h ↦ hjS (h.symm ▸ Finset.max'_mem S hS_ne)
      have hquasi := poissonWeight_strictQuasiconcave hlam
        (lt_of_le_of_ne hlj hl_ne) (lt_of_le_of_ne hju hj_ne)
      rcases Finset.mem_image.mp (Finset.min'_mem S hS_ne) with ⟨r₁, hr₁, hσr₁⟩
      rcases Finset.mem_image.mp (Finset.max'_mem S hS_ne) with ⟨r₂, hr₂, hσr₂⟩
      have hj_ge : n + 1 ≤ σ.symm j := by
        by_contra! hlt
        exact hjS (Finset.mem_image.mpr ⟨σ.symm j, Finset.mem_range.mpr hlt, σ.apply_symm_apply j⟩)
      have hanti := Sequence.decRearr_antitone (poissonWeight lam) (poissonWeight_pos lam hlam)
        (tendsto_poissonWeight_zero lam hlam.le)
      have hjl : poissonWeight lam j ≤ poissonWeight lam l := by
        have h1 := hanti ((Finset.mem_range.mp hr₁).le.trans hj_ge)
        rwa [Sequence.decRearr_apply, Sequence.decRearr_apply, σ.apply_symm_apply, hσr₁] at h1
      have hju' : poissonWeight lam j ≤ poissonWeight lam u := by
        have h2 := hanti ((Finset.mem_range.mp hr₂).le.trans hj_ge)
        rwa [Sequence.decRearr_apply, Sequence.decRearr_apply, σ.apply_symm_apply, hσr₂] at h2
      exact absurd (le_min hjl hju') (not_le_of_gt hquasi)
  have hlu : l ≤ u := Finset.min'_le S u (Finset.max'_mem S hS_ne)
  have hcard : S.card = n + 1 := by
    rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range]
  have hu_eq : u = l + n := by
    have h1 : S.card = (Finset.Icc l u).card := congrArg Finset.card hS_eq
    rw [hcard, Nat.card_Icc] at h1
    omega
  refine ⟨l, ?_, fun m ↦ ?_⟩
  · rw [poissonPartialSum_def, poissonWindowSum_def, ← hu_eq, ← hS_eq,
      Finset.sum_image (fun x _ y _ h ↦ σ.injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [poissonDecRearr_eq hlam, Sequence.decRearr_apply]
  · rw [poissonWindowSum_def, poissonPartialSum_def, poissonDecRearr_eq hlam]
    refine Sequence.sum_le_sum_range_decRearr (poissonWeight lam) (poissonWeight_pos lam hlam)
      (tendsto_poissonWeight_zero lam hlam.le) (Finset.Icc m (m + n)) (n + 1) ?_
    rw [Nat.card_Icc]
    omega

/-- Window threshold `c_m = ((m + 1) * ... * (m + n + 1)) ^ (1 / (n + 1))` for Lemma 1. -/
def poissonWindowThreshold (n m : ℕ) : ℝ :=
  ((∏ j ∈ Finset.range (n + 1), ((m + j + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((n : ℝ) + 1))

/-- Definitional unfolding of `poissonWindowThreshold`. -/
lemma poissonWindowThreshold_def (n m : ℕ) :
    poissonWindowThreshold n m =
      ((∏ j ∈ Finset.range (n + 1), ((m + j + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((n : ℝ) + 1)) :=
  rfl

private def poissonWindowProd (n m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (n + 1), ((m + j + 1 : ℕ) : ℝ)

private lemma poissonWindowProd_pos (n m : ℕ) : 0 < poissonWindowProd n m := by
  rw [poissonWindowProd]
  exact Finset.prod_pos fun j _ ↦ by positivity

private lemma factorial_mul_poissonWindowProd (n m : ℕ) :
    (m.factorial : ℝ) * poissonWindowProd n m = ((m + n + 1).factorial : ℝ) := by
  rw [poissonWindowProd]
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, add_zero, Nat.factorial_succ]
    push_cast
    ring
  | succ n ih =>
    have hfac : ((m + (n + 1) + 1).factorial : ℝ) =
        ((m + n + 2 : ℕ) : ℝ) * ((m + n + 1).factorial : ℝ) := by
      rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    rw [Finset.prod_range_succ, ← mul_assoc, ih, hfac]
    push_cast
    ring

private lemma poissonWindowProd_strictMono (n : ℕ) : StrictMono (poissonWindowProd n) := by
  intro m₁ m₂ hm
  rw [poissonWindowProd, poissonWindowProd]
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, add_zero]
    exact Nat.cast_lt.mpr (by omega)
  | succ n ih =>
    rw [Finset.prod_range_succ (n := n + 1), Finset.prod_range_succ (n := n + 1)]
    have hpos : (0 : ℝ) < ∏ j ∈ Finset.range (n + 1), ((m₁ + j + 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun j _ ↦ by positivity
    have hlast : ((m₁ + (n + 1) + 1 : ℕ) : ℝ) < ((m₂ + (n + 1) + 1 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    calc
      (∏ j ∈ Finset.range (n + 1), ((m₁ + j + 1 : ℕ) : ℝ)) *
          ((m₁ + (n + 1) + 1 : ℕ) : ℝ)
        ≤ (∏ j ∈ Finset.range (n + 1), ((m₂ + j + 1 : ℕ) : ℝ)) *
            ((m₁ + (n + 1) + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right ih.le (by positivity)
      _ < (∏ j ∈ Finset.range (n + 1), ((m₂ + j + 1 : ℕ) : ℝ)) *
            ((m₂ + (n + 1) + 1 : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_left hlast (hpos.trans ih)

private lemma poissonWindowThreshold_pos (n m : ℕ) : 0 < poissonWindowThreshold n m := by
  rw [poissonWindowThreshold_def]
  exact Real.rpow_pos_of_pos (poissonWindowProd_pos n m) _

private lemma poissonWindowThreshold_strictMono (n : ℕ) :
    StrictMono (poissonWindowThreshold n) := by
  intro m₁ m₂ hm
  rw [poissonWindowThreshold_def, poissonWindowThreshold_def]
  exact Real.rpow_lt_rpow (poissonWindowProd_pos n m₁).le
    (poissonWindowProd_strictMono n hm) (by positivity)

private lemma poissonWindowThreshold_pow (n m : ℕ) :
    (poissonWindowThreshold n m) ^ (n + 1) = poissonWindowProd n m := by
  rw [poissonWindowThreshold_def]
  change (poissonWindowProd n m ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^ (n + 1) = poissonWindowProd n m
  rw [← Real.rpow_natCast, ← Real.rpow_mul (poissonWindowProd_pos n m).le]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one, one_div_mul_cancel hn, Real.rpow_one]

private lemma nat_add_one_le_poissonWindowThreshold (n m : ℕ) :
    (m : ℝ) + 1 ≤ poissonWindowThreshold n m := by
  have hpow : ((m : ℝ) + 1) ^ (n + 1) ≤ (poissonWindowThreshold n m) ^ (n + 1) := by
    rw [poissonWindowThreshold_pow, poissonWindowProd]
    induction n with
    | zero =>
      simp only [zero_add, pow_one, Finset.range_one, Finset.prod_singleton, add_zero]
      norm_cast
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hlast : (m : ℝ) + 1 ≤ ((m + (n + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ m + (n + 1) + 1)
      exact mul_le_mul ih hlast (by positivity) (Finset.prod_nonneg fun j _ ↦ by positivity)
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (poissonWindowThreshold_pos n m).le hpow

private lemma poissonWeight_window_right_eq {lam : ℝ} (hlam : 0 < lam) (n m : ℕ) :
    poissonWeight lam (m + n + 1) =
      (lam ^ (n + 1) / poissonWindowProd n m) * poissonWeight lam m := by
  rw [poissonWeight_def, poissonWeight_def, ← factorial_mul_poissonWindowProd n m]
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hp : poissonWindowProd n m ≠ 0 := (poissonWindowProd_pos n m).ne'
  rw [show m + n + 1 = m + (n + 1) by omega, pow_add]
  field_simp

private lemma poissonWindowSum_succ_sub (n m : ℕ) (lam : ℝ) :
    poissonWindowSum n (m + 1) lam - poissonWindowSum n m lam =
      poissonWeight lam (m + n + 1) - poissonWeight lam m := by
  rw [poissonWindowSum_def, poissonWindowSum_def]
  have h1 : Finset.Icc (m + 1) (m + 1 + n) =
      insert (m + n + 1) (Finset.Icc (m + 1) (m + n)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h2 : Finset.Icc m (m + n) = insert m (Finset.Icc (m + 1) (m + n)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  ring

private lemma poissonWindowSum_succ_le_of_le {lam : ℝ} (hlam : 0 < lam) (n m : ℕ)
    (hle : lam ≤ poissonWindowThreshold n m) :
    poissonWindowSum n (m + 1) lam ≤ poissonWindowSum n m lam := by
  have hpow : lam ^ (n + 1) ≤ poissonWindowProd n m := by
    rw [← poissonWindowThreshold_pow n m]
    exact pow_le_pow_left₀ hlam.le hle (n + 1)
  have hratio : lam ^ (n + 1) / poissonWindowProd n m ≤ 1 :=
    (div_le_one (poissonWindowProd_pos n m)).mpr hpow
  have hwt : poissonWeight lam (m + n + 1) ≤ poissonWeight lam m := by
    rw [poissonWeight_window_right_eq hlam n m]
    simpa using mul_le_mul_of_nonneg_right hratio (poissonWeight_pos lam hlam m).le
  linarith [poissonWindowSum_succ_sub n m lam]

private lemma poissonWindowSum_le_succ_of_le {lam : ℝ} (hlam : 0 < lam) (n m : ℕ)
    (hle : poissonWindowThreshold n m ≤ lam) :
    poissonWindowSum n m lam ≤ poissonWindowSum n (m + 1) lam := by
  have hpow : poissonWindowProd n m ≤ lam ^ (n + 1) := by
    rw [← poissonWindowThreshold_pow n m]
    exact pow_le_pow_left₀ (poissonWindowThreshold_pos n m).le hle (n + 1)
  have hratio : 1 ≤ lam ^ (n + 1) / poissonWindowProd n m :=
    (one_le_div (poissonWindowProd_pos n m)).mpr hpow
  have hwt : poissonWeight lam m ≤ poissonWeight lam (m + n + 1) := by
    rw [poissonWeight_window_right_eq hlam n m]
    simpa using mul_le_mul_of_nonneg_right hratio (poissonWeight_pos lam hlam m).le
  linarith [poissonWindowSum_succ_sub n m lam]

private lemma poissonPartialSum_eq_windowSum_zero {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (hle : lam ≤ poissonWindowThreshold n 0) :
    poissonPartialSum n lam = poissonWindowSum n 0 lam := by
  obtain ⟨l, hEq, hmax⟩ := exists_poissonPartialSum_eq_windowSum n hlam
  have hdec : ∀ k : ℕ, poissonWindowSum n k lam ≤ poissonWindowSum n 0 lam := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hk : lam ≤ poissonWindowThreshold n k :=
        hle.trans ((poissonWindowThreshold_strictMono n).monotone (Nat.zero_le k))
      exact (poissonWindowSum_succ_le_of_le hlam n k hk).trans ih
  exact le_antisymm (hEq ▸ hdec l) (hmax 0)

private lemma poissonPartialSum_eq_windowSum_succ {lam : ℝ} (hlam : 0 < lam) (n m : ℕ)
    (hlo : poissonWindowThreshold n m ≤ lam) (hhi : lam ≤ poissonWindowThreshold n (m + 1)) :
    poissonPartialSum n lam = poissonWindowSum n (m + 1) lam := by
  obtain ⟨l, hEq, hmax⟩ := exists_poissonPartialSum_eq_windowSum n hlam
  have hle_left : ∀ d k : ℕ, k + d = m + 1 →
      poissonWindowSum n k lam ≤ poissonWindowSum n (m + 1) lam := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [add_zero] at hk
      rw [hk]
    | succ d ih =>
      intro k hk
      have hk_thr : poissonWindowThreshold n k ≤ lam :=
        ((poissonWindowThreshold_strictMono n).monotone (by omega)).trans hlo
      exact (poissonWindowSum_le_succ_of_le hlam n k hk_thr).trans (ih (k + 1) (by omega))
  have hle_right : ∀ d k : ℕ, k = m + 1 + d →
      poissonWindowSum n k lam ≤ poissonWindowSum n (m + 1) lam := by
    intro d
    induction d with
    | zero =>
      intro k hk
      rw [add_zero] at hk
      rw [hk]
    | succ d ih =>
      intro k hk
      have hkd : lam ≤ poissonWindowThreshold n (m + 1 + d) :=
        hhi.trans ((poissonWindowThreshold_strictMono n).monotone (by omega))
      rw [hk, show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega]
      exact (poissonWindowSum_succ_le_of_le hlam n (m + 1 + d) hkd).trans (ih (m + 1 + d) rfl)
  rcases le_total l (m + 1) with hl | hl
  · exact le_antisymm (hEq ▸ hle_left (m + 1 - l) l (by omega)) (hmax (m + 1))
  · exact le_antisymm (hEq ▸ hle_right (l - (m + 1)) l (by omega)) (hmax (m + 1))

private def poissonWeightDeriv (lam : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then -poissonWeight lam 0 else poissonWeight lam (k - 1) - poissonWeight lam k

private lemma hasDerivAt_poissonWeight (lam : ℝ) (k : ℕ) :
    HasDerivAt (fun x ↦ poissonWeight x k) (poissonWeightDeriv lam k) lam := by
  cases k with
  | zero =>
    have hfn : (fun x ↦ poissonWeight x 0) = fun x ↦ Real.exp (-x) :=
      funext poissonWeight_zero_nat
    rw [hfn, poissonWeightDeriv]
    simp only [↓reduceIte, poissonWeight_zero_nat]
    simpa [neg_mul] using (hasDerivAt_id lam).neg.exp
  | succ k =>
    have hfn : (fun x ↦ poissonWeight x (k + 1)) =
        fun x ↦ (Real.exp (-x) * x ^ (k + 1)) / ((k + 1).factorial : ℝ) := by
      ext x
      rw [poissonWeight_def]
    rw [hfn, poissonWeightDeriv]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h1 : HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-lam) * (-1)) lam :=
      (hasDerivAt_id lam).neg.exp
    have h2 : HasDerivAt (fun x ↦ x ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * lam ^ k) lam :=
      hasDerivAt_pow (k + 1) lam
    have hdiv := (h1.mul h2).div_const (((k + 1).factorial : ℕ) : ℝ)
    convert hdiv using 1
    rw [Nat.add_sub_cancel, poissonWeight_def, poissonWeight_def, Nat.factorial_succ]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp
    ring

private lemma hasDerivAt_poissonWindowSum_zero (n : ℕ) (lam : ℝ) :
    HasDerivAt (poissonWindowSum n 0) (-poissonWeight lam n) lam := by
  have hderiv_eq :
      (∑ k ∈ Finset.range (n + 1), poissonWeightDeriv lam k) = -poissonWeight lam n := by
    induction n with
    | zero =>
      rw [zero_add, Finset.sum_range_one, poissonWeightDeriv]
      simp only [↓reduceIte]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, poissonWeightDeriv]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      ring
  have hfn : poissonWindowSum n 0 =
      ∑ k ∈ Finset.range (n + 1), fun x ↦ poissonWeight x k := by
    ext x
    rw [poissonWindowSum_def, zero_add, Finset.sum_apply]
    congr 1
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hfn, ← hderiv_eq]
  exact HasDerivAt.sum (u := Finset.range (n + 1)) (fun k _ ↦ hasDerivAt_poissonWeight lam k)

private lemma hasDerivAt_poissonWindowSum_succ (n m : ℕ) (lam : ℝ) :
    HasDerivAt (poissonWindowSum n (m + 1))
      (poissonWeight lam m - poissonWeight lam (m + 1 + n)) lam := by
  have hderiv_eq : (∑ k ∈ Finset.Icc (m + 1) (m + 1 + n), poissonWeightDeriv lam k) =
      poissonWeight lam m - poissonWeight lam (m + 1 + n) := by
    induction n with
    | zero =>
      rw [add_zero, Finset.Icc_self, Finset.sum_singleton, poissonWeightDeriv]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    | succ n ih =>
      have hIcc : Finset.Icc (m + 1) (m + 1 + (n + 1)) =
          insert (m + 1 + (n + 1)) (Finset.Icc (m + 1) (m + 1 + n)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih, poissonWeightDeriv]
      simp only [show m + 1 + (n + 1) ≠ 0 by omega, ↓reduceIte,
        show m + 1 + (n + 1) - 1 = m + 1 + n by omega]
      ring
  have hfn : poissonWindowSum n (m + 1) =
      ∑ k ∈ Finset.Icc (m + 1) (m + 1 + n), fun x ↦ poissonWeight x k := by
    ext x
    rw [poissonWindowSum_def, Finset.sum_apply]
  rw [hfn, ← hderiv_eq]
  exact HasDerivAt.sum (u := Finset.Icc (m + 1) (m + 1 + n))
    (fun k _ ↦ hasDerivAt_poissonWeight lam k)

private lemma strictAntiOn_poissonPartialSum_Ioc_zero (n : ℕ) :
    StrictAntiOn (poissonPartialSum n) (Set.Ioc 0 (poissonWindowThreshold n 0)) := by
  have hcont : Continuous (poissonWindowSum n 0) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_poissonWindowSum_zero n x).differentiableAt.continuousAt
  have hanti : StrictAntiOn (poissonWindowSum n 0) (Set.Ioc 0 (poissonWindowThreshold n 0)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (poissonWindowThreshold n 0))
      hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_poissonWindowSum_zero n x).deriv]
    exact neg_neg_of_pos (poissonWeight_pos x hx.1 n)
  intro x hx y hy hxy
  rw [poissonPartialSum_eq_windowSum_zero hx.1 n hx.2,
    poissonPartialSum_eq_windowSum_zero hy.1 n hy.2]
  exact hanti hx hy hxy

private lemma strictAntiOn_poissonPartialSum_Icc_succ (n m : ℕ) :
    StrictAntiOn (poissonPartialSum n)
      (Set.Icc (poissonWindowThreshold n m) (poissonWindowThreshold n (m + 1))) := by
  have hcont : Continuous (poissonWindowSum n (m + 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_poissonWindowSum_succ n m x).differentiableAt.continuousAt
  have hanti : StrictAntiOn (poissonWindowSum n (m + 1))
      (Set.Icc (poissonWindowThreshold n m) (poissonWindowThreshold n (m + 1))) := by
    refine strictAntiOn_of_deriv_neg
      (convex_Icc (poissonWindowThreshold n m) (poissonWindowThreshold n (m + 1)))
      hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := (poissonWindowThreshold_pos n m).trans hx.1
    rw [(hasDerivAt_poissonWindowSum_succ n m x).deriv]
    have hpow : poissonWindowProd n m < x ^ (n + 1) := by
      rw [← poissonWindowThreshold_pow n m]
      exact pow_lt_pow_left₀ hx.1 (poissonWindowThreshold_pos n m).le (Nat.succ_ne_zero n)
    have hratio : 1 < x ^ (n + 1) / poissonWindowProd n m :=
      (one_lt_div (poissonWindowProd_pos n m)).mpr hpow
    have hwt : poissonWeight x m < poissonWeight x (m + 1 + n) := by
      rw [show m + 1 + n = m + n + 1 by omega, poissonWeight_window_right_eq hx_pos n m]
      simpa using mul_lt_mul_of_pos_right hratio (poissonWeight_pos x hx_pos m)
    exact sub_neg.mpr hwt
  intro x hx y hy hxy
  have hx_pos : 0 < x := (poissonWindowThreshold_pos n m).trans_le hx.1
  have hy_pos : 0 < y := (poissonWindowThreshold_pos n m).trans_le hy.1
  rw [poissonPartialSum_eq_windowSum_succ hx_pos n m hx.1 hx.2,
    poissonPartialSum_eq_windowSum_succ hy_pos n m hy.1 hy.2]
  exact hanti hx hy hxy

private lemma strictAntiOn_poissonPartialSum_Ioc (n k : ℕ) :
    StrictAntiOn (poissonPartialSum n) (Set.Ioc 0 (poissonWindowThreshold n k)) := by
  induction k with
  | zero => exact strictAntiOn_poissonPartialSum_Ioc_zero n
  | succ k ih =>
    have hstep := strictAntiOn_poissonPartialSum_Icc_succ n k
    have hck_pos : 0 < poissonWindowThreshold n k := poissonWindowThreshold_pos n k
    intro x hx y hy hxy
    rcases le_or_gt y (poissonWindowThreshold n k) with hyk | hyk
    · exact ih ⟨hx.1, hxy.le.trans hyk⟩ ⟨hy.1, hyk⟩ hxy
    · rcases le_or_gt (poissonWindowThreshold n k) x with hxk | hxk
      · exact hstep ⟨hxk, hx.2⟩ ⟨hyk.le, hy.2⟩ hxy
      · have h1 := ih ⟨hx.1, hxk.le⟩ ⟨hck_pos, le_rfl⟩ hxk
        have h2 := hstep ⟨le_rfl, (poissonWindowThreshold_strictMono n (Nat.lt_succ_self k)).le⟩
          ⟨hyk.le, hy.2⟩ hyk
        exact h2.trans h1

/-- Section 3, Lemma 1: for every `n : ℕ`, the partial sum
`S_n(lam) = ∑_{k=0}^n q_k(lam)` of the decreasing rearrangement of Poisson weights is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_poissonPartialSum (n : ℕ) :
    StrictAntiOn (poissonPartialSum n) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  obtain ⟨k, hk⟩ := exists_nat_gt lam₂
  have hle : lam₂ ≤ poissonWindowThreshold n k :=
    (by linarith : lam₂ ≤ (k : ℝ) + 1).trans (nat_add_one_le_poissonWindowThreshold n k)
  exact strictAntiOn_poissonPartialSum_Ioc n k ⟨hlam₁, hlt.le.trans hle⟩ ⟨hlam₂, hle⟩ hlt

end Papers.arxiv_2403_08805
