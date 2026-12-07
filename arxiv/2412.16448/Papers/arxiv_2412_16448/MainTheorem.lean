module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmas Kravaris, "Lower Bounds for the
   Universal TSP on the Plane", arXiv:2412.16448, https://arxiv.org/abs/2412.16448, DOI:
   https://doi.org/10.1007/s00454-026-00850-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16448.Basic
public import Papers.arxiv_2412_16448.BacktrackCharging
import Papers.arxiv_2412_16448.RandomLine
import Papers.arxiv_2412_16448.ZigZagRatio
import Papers.arxiv_2412_16448.OrderGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Case A / Case B Dichotomy and Main Universal TSP Lower Bound

Formalization of Section 2 (`main.tex`, lines 204–275) and Theorem 1.2 (`main.tex`, lines 122–128)
of Cosmas Kravaris, *"Lower bounds for the universal TSP on the plane"*
(`main.tex`, `arXiv:2412.16448v2`):

1. `caseA_or_caseB`: unconditional dichotomy for any linear order on `[0, 1]^2` and admissible
   scale/angle parameters `(r, M)`.
2. `exists_frequently_orderRatio_lower_bound`: unconditional lower bound
   `orderCost S ≥ C √(log |S| / log log |S|) tsp S` for infinitely many sizes `|S|`, proved
   under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. `main_theorem`: unconditional all-`n` lower bound `OR_≤(n) ≳ √(log n / log log n)`, proved
   under standard Lean axioms by combining `asymptotic_dichotomy` with the Erschler–Mitrofanov
   order-gap theorem `erschler_mitrofanov_order_gap` from `OrderGap.lean`.
4. `spiral_radius_exceeds_half_at_sq` and `orderRatio_le_pred`: counterexample lemmas backing
   the two statement refinements documented in `README.md` (`## Formalization Notes`).
5. `exists_backtrackChoice` and `exists_backtrack_ratio_witness`: unconditional non-vacuity
   witnesses for `BacktrackChoice` and the Case-A ratio theorem `backtrack_ratio_of_sigma_gt`.

## Main declarations

- `Papers.arxiv_2412_16448.caseA_or_caseB`
- `Papers.arxiv_2412_16448.exists_frequently_orderRatio_lower_bound`
- `Papers.arxiv_2412_16448.main_theorem`
- `Papers.arxiv_2412_16448.spiral_radius_exceeds_half_at_sq`
- `Papers.arxiv_2412_16448.orderRatio_le_pred`
- `Papers.arxiv_2412_16448.exists_backtrackChoice`
- `Papers.arxiv_2412_16448.exists_backtrack_ratio_witness`

## Source correspondence

- `main.tex`, Theorem 1.2 (lines 122–128) and Section 2 (lines 204–275).

## Formalization notes

See `README.md` (`## Formalization Notes`) for the spiral chain index cap `K = ⌊M^2 / 50⌋`,
path-TSP order-ratio ceiling `OR_≤(n) ≤ n - 1`, and constant adjustments.
-/

public section
namespace Papers.arxiv_2412_16448

private theorem sixteen_le_of_M_bound {M r : ℕ} (hM : 180 ^ 2 < M)
    (hM_bound : (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) :
    16 ≤ r := by
  by_contra hlt
  have hr15 : r ≤ 15 := by omega
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rcases le_or_gt r 1 with hr1 | hr2
  · have hlog0 : Real.log (r : ℝ) = 0 := by
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have h0 : ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) = 0 := by
      rw [hlog0, div_zero, Real.zero_rpow (by norm_num)]
    linarith
  · have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
      rwa [Real.log_exp] at h
    have hlogr : (1 / 2 : ℝ) < Real.log (r : ℝ) :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hr2))
    have hdiv_le : (r : ℝ) / Real.log (r : ℝ) ≤ 30 := by
      have hr_real : (r : ℝ) ≤ 15 := by exact_mod_cast hr15
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hrpow_le : ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) ≤ 30 := by
      have h1 : ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) ≤ (30 : ℝ) ^ ((1 : ℝ) / 9) :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
      have h2 : (30 : ℝ) ^ ((1 : ℝ) / 9) ≤ (30 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h2
      exact h1.trans h2
    linarith

private theorem log_pos_of_sixteen_le {r : ℕ} (hr : 16 ≤ r) : 2 < Real.log (r : ℝ) := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (r : ℝ) := by
    have hr_real : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 2 := by gcongr
      _ < (r : ℝ) := by linarith
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2; rwa [Real.log_exp] at hlog

private theorem caseA_width_lt_length {M r : ℕ} (hM : 180 ^ 2 < M) (hr : 16 ≤ r)
    (hM_bound : (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) :
    1000 * Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)) < (1 / 100 : ℝ) / (M : ℝ) ^ 4 := by
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog_gt := log_pos_of_sixteen_le hr; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_div_log_pos : 0 < (r : ℝ) / Real.log (r : ℝ) := by positivity
  have hM9 : (M : ℝ) ^ 9 ≤ ((1 / 10 ^ 45 : ℝ) * (r : ℝ)) / Real.log (r : ℝ) := by
    have hpow := pow_le_pow_left₀ hM_pos.le hM_bound 9
    rw [mul_pow, ← Real.rpow_natCast (((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) 9,
      ← Real.rpow_mul hr_div_log_pos.le,
      show (1 / 10 ^ 5 : ℝ) ^ 9 = 1 / 10 ^ 45 by norm_num] at hpow
    norm_num at hpow; rw [← mul_div_assoc] at hpow; norm_num at hpow ⊢; exact hpow
  have hprod : (M : ℝ) * Real.log (r : ℝ) / (r : ℝ) ≤ ((1 / 10 ^ 22 : ℝ) / (M : ℝ) ^ 4) ^ 2 := by
    rw [div_le_iff₀ hr_pos, show ((1 / 10 ^ 22 : ℝ) / (M : ℝ) ^ 4) ^ 2 * (r : ℝ) =
      ((1 / 10 ^ 44 : ℝ) * (r : ℝ)) / (M : ℝ) ^ 8 by ring, le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.log (r : ℝ))).mp hM9
    nlinarith [show (M : ℝ) * Real.log (r : ℝ) * (M : ℝ) ^ 8 = (M : ℝ) ^ 9 * Real.log (r : ℝ) by
      ring]
  have hsqrt : Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ)) ≤ (1 / 10 ^ 22 : ℝ) / (M : ℝ) ^ 4 :=
    (Real.sqrt_le_sqrt hprod).trans (Real.sqrt_sq (by positivity)).le
  exact (mul_le_mul_of_nonneg_left hsqrt (by norm_num)).trans_lt
    ((div_lt_div_of_pos_right (by norm_num : 1000 * (1 / 10 ^ 22 : ℝ) < 1 / 100)
      (by positivity : (0 : ℝ) < (M : ℝ) ^ 4)).trans_eq' (by ring))

private theorem gridAngle_def (M : ℕ) (k : ZMod M) :
    gridAngle M k = 2 * Real.pi * (k.val : ℝ) / (M : ℝ) := rfl

private theorem normalCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ x = -Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

private theorem tangentCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := rfl

private theorem memDyadicSquare_def {t : ℕ} (Q : DyadicSquare t) (p : UnitSquare) :
    memDyadicSquare Q p ↔
      (Q.a.1 : ℝ) * dyadicSide t ≤ p.1 0 ∧ p.1 0 ≤ ((Q.a.1 : ℝ) + 1) * dyadicSide t ∧
      (Q.b.1 : ℝ) * dyadicSide t ≤ p.1 1 ∧ p.1 1 ≤ ((Q.b.1 : ℝ) + 1) * dyadicSide t := Iff.rfl

private theorem orderCost_def {α : Type*} [MetricSpace α] [LinearOrder α] (S : Finset α) :
    orderCost S = pathCost (S.sort (· ≤ ·)) := rfl

private theorem centerPoint_def : centerPoint = !₂[(1 / 2 : ℝ), 1 / 2] := rfl

private noncomputable def sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    List UnitSquare :=
  @Finset.sort UnitSquare S (fun x y ↦ le.le x y) le.toDecidableLE
    ⟨fun {a} {b} {c} ↦ le.le_trans a b c⟩ ⟨fun {a} {b} ↦ le.le_antisymm a b⟩ ⟨le.le_total⟩

private theorem mem_sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare)
    (x : UnitSquare) :
    x ∈ sortWith le S ↔ x ∈ S :=
  @Finset.mem_sort UnitSquare S (fun a b ↦ le.le a b) le.toDecidableLE _ _ _ x

private theorem nodup_sortWith (le : LinearOrder UnitSquare) (S : Finset UnitSquare) :
    (sortWith le S).Nodup :=
  @Finset.sort_nodup UnitSquare S (fun a b ↦ le.le a b) le.toDecidableLE _ _ _

private theorem nonempty_backtrackChoice_iff (M r : ℕ) (le : LinearOrder UnitSquare) (l w : ℝ) :
    Nonempty (BacktrackChoice M r le l w) ↔
      ∀ (k : ℕ) (_hk : k ≤ r) (Q : DyadicSquare k), ContainsBacktrack M le Q l w := by
  refine ⟨fun ⟨c⟩ k hk Q ↦ ⟨c.bt k hk Q, c.p_mem k hk Q, c.rect₁_mem k hk Q, c.rect₂_mem k hk Q⟩,
    fun hall ↦ ⟨{
      bt := fun k hk Q ↦ Classical.choose (hall k hk Q),
      p_mem := fun k hk Q ↦ (Classical.choose_spec (hall k hk Q)).1,
      rect₁_mem := fun k hk Q ↦ (Classical.choose_spec (hall k hk Q)).2.1,
      rect₂_mem := fun k hk Q ↦ (Classical.choose_spec (hall k hk Q)).2.2 }⟩⟩

/-- **Case A / Case B dichotomy (`main.tex`, Proposition 2.1, lines 219–226)**: for admissible
`(r, M)`, either Case A (`|S| ≤ 2^(r + 5)`, ratio `≥ 10^(-10) √(r / (M^9 log r))`) or Case B
(`2 ≤ |S|`, `(S.card : ℝ) ≤ 10 * M^(2/3)`, ratio `≥ (1 / 20000) max(M^(1/3), √|S|)`) holds. -/
theorem caseA_or_caseB (le : LinearOrder UnitSquare) (r M : ℕ)
    (hM : 180 ^ 2 < M) (hM4 : 4 ∣ M)
    (hM_bound : (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9)) :
    (∃ S : Finset UnitSquare, 2 ≤ S.card ∧ S.card ≤ 2 ^ (r + 5) ∧
      (1 / 10 ^ 10 : ℝ) * Real.sqrt ((r : ℝ) / ((M : ℝ) ^ 9 * Real.log (r : ℝ))) ≤
        @orderCost UnitSquare _ le S / tsp S) ∨
    (∃ S : Finset UnitSquare, 2 ≤ S.card ∧ (S.card : ℝ) ≤ 10 * (M : ℝ) ^ ((2 : ℝ) / 3) ∧
      (1 / 20000 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤ @orderCost UnitSquare _ le S / tsp S ∧
      (1 / 20000 : ℝ) * Real.sqrt (S.card : ℝ) ≤ @orderCost UnitSquare _ le S / tsp S) := by
  have hr : 16 ≤ r := sixteen_le_of_M_bound hM hM_bound
  let l : ℝ := (1 / 100 : ℝ) / (M : ℝ) ^ 4
  let w : ℝ := 1000 * Real.sqrt ((M : ℝ) * Real.log (r : ℝ) / (r : ℝ))
  by_cases hchoice : Nonempty (BacktrackChoice M r le l w)
  · exact Or.inl (caseA_lower_bound hM hM_bound rfl rfl hchoice)
  · right; rw [nonempty_backtrackChoice_iff] at hchoice; push Not at hchoice
    rcases hchoice with ⟨t, _, Q, hno_bt⟩
    have hw_pos : 0 < w := by
      have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hlog_gt : 2 < Real.log (r : ℝ) := log_pos_of_sixteen_le hr; dsimp [w]; positivity
    exact caseB_lower_bound hM hM4 hw_pos
      (caseA_width_lt_length hM hr hM_bound) le_rfl le ⟨t, Q, hno_bt⟩

/-! ### Section 2 & Theorem 1.2: Padding, frequent lower bound, and main theorem -/

private theorem pathCost_append_cons (L₁ : List UnitSquare) (x : UnitSquare)
    (L₂ : List UnitSquare) :
    pathCost (L₁ ++ x :: L₂) = pathCost (L₁ ++ [x]) + pathCost (x :: L₂) := by
  induction L₁ with
  | nil => simp
  | cons a as ih => cases as <;> simp_all [pathCost_cons_cons, add_assoc]

private theorem pathCost_insert_detour {L : List UnitSquare} {x₀ y : UnitSquare} (hx₀ : x₀ ∈ L) :
    ∃ L' : List UnitSquare, (∀ z ∈ L, z ∈ L') ∧ y ∈ L' ∧
      pathCost L' ≤ pathCost L + 2 * dist y x₀ := by
  rcases List.append_of_mem hx₀ with ⟨L₁, L₂, rfl⟩
  refine ⟨L₁ ++ x₀ :: y :: x₀ :: L₂, ?_, by simp, ?_⟩
  · intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢
    rcases hz with h1 | rfl | h2 <;> simp [*]
  · rw [pathCost_append_cons L₁ x₀ L₂, pathCost_append_cons L₁ x₀ (y :: x₀ :: L₂),
      pathCost_cons_cons, pathCost_cons_cons, dist_comm x₀ y]; linarith

private theorem pad_finset_preserve_ratio (le : LinearOrder UnitSquare)
    {S₀ : Finset UnitSquare} (hcard2 : 2 ≤ S₀.card) {n : ℕ} (hle_n : S₀.card ≤ n) :
    ∃ S : Finset UnitSquare, S.card = n ∧
      @orderCost UnitSquare _ le S₀ ≤ @orderCost UnitSquare _ le S ∧ tsp S ≤ 3 * tsp S₀ := by
  classical
  have htsp_pos := tsp_pos_of_two_le_card hcard2
  rcases Finset.card_pos.mp (by omega : 0 < S₀.card) with ⟨x₀, hx₀⟩
  let k := n - S₀.card; let ε : ℝ := tsp S₀ / (4 * ((k + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T, hT_card, hdisj, hnear⟩ := exists_disjoint_finset_near S₀ x₀ k hε
  refine ⟨S₀ ∪ T, ?_, orderCost_mono_subset Finset.subset_union_left, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj.symm, hT_card]; omega
  · have hne₀ : {x : ℝ | ∃ σ : Fin S₀.card ≃ S₀,
        x = pathCost (List.ofFn fun i ↦ (σ i : UnitSquare))}.Nonempty := ⟨_, S₀.equivFin.symm, rfl⟩
    rcases exists_lt_of_csInf_lt hne₀ (by linarith : tsp S₀ < 2 * tsp S₀) with ⟨_, ⟨σ, rfl⟩, hσ_lt⟩
    let L₀ := List.ofFn fun i : Fin S₀.card ↦ (σ i : UnitSquare)
    have hcov₀ : ∀ x ∈ S₀, x ∈ L₀ := fun x hx ↦ List.mem_ofFn.mpr ⟨σ.symm ⟨x, hx⟩, by simp⟩
    have hdetour : ∀ (F : Finset UnitSquare), (∀ y ∈ F, dist y x₀ ≤ ε) →
        ∃ L : List UnitSquare, (∀ z ∈ L₀, z ∈ L) ∧ (∀ y ∈ F, y ∈ L) ∧
          pathCost L ≤ pathCost L₀ + 2 * (F.card : ℝ) * ε := by
      intro F; induction F using Finset.induction with
      | empty => intro _; exact ⟨L₀, fun _ h ↦ h, by simp, by simp⟩
      | @insert a F' ha ih =>
        intro hF_near; rcases ih (fun y hy ↦ hF_near y (Finset.mem_insert_of_mem hy)) with
          ⟨L₁, hL₁_cov, hF'_cov, hL₁_cost⟩
        rcases pathCost_insert_detour (hL₁_cov x₀ (hcov₀ x₀ hx₀)) (y := a) with
          ⟨L₂, hL₂_cov, ha_L₂, hL₂_cost⟩
        refine ⟨L₂, fun z hz ↦ hL₂_cov z (hL₁_cov z hz), ?_, ?_⟩
        · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
          exacts [ha_L₂, hL₂_cov y (hF'_cov y hy')]
        · rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
          linarith [hF_near a (Finset.mem_insert_self a F')]
    rcases hdetour T hnear with ⟨L, hL_cov₀, hL_covT, hL_cost⟩
    have hcov_all : ∀ z ∈ S₀ ∪ T, z ∈ L := fun z hz ↦
      (Finset.mem_union.mp hz).elim (fun h ↦ hL_cov₀ z (hcov₀ z h)) (fun h ↦ hL_covT z h)
    have h2kε : 2 * (T.card : ℝ) * ε ≤ tsp S₀ := by
      rw [hT_card]; dsimp [ε]
      have hdiv1 : (k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; push_cast; linarith
      have heq : 2 * (k : ℝ) * (tsp S₀ / (4 * ((k + 1 : ℕ) : ℝ))) =
          ((k : ℝ) / (2 * ((k + 1 : ℕ) : ℝ))) * tsp S₀ := by ring
      nlinarith
    exact (tsp_le_pathCost hcov_all).trans (by linarith)

private theorem exists_r_threshold (M : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, 16 ≤ r ∧ (10 ^ 13 : ℝ) ≤ Real.log (r : ℝ) ∧
      (M : ℝ) ≤ (1 / 10 ^ 5 : ℝ) * ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) := by
  let B₁ : ℝ := Real.exp ((10 : ℝ) ^ 13); let B₂ : ℝ := (2 * (10 ^ 5 * (M : ℝ)) ^ 9) ^ 2
  refine ⟨max 16 (max (Nat.ceil B₁) (Nat.ceil B₂)), fun r hr ↦ ?_⟩
  have hrB₁ : B₁ ≤ (r : ℝ) := (Nat.le_ceil B₁).trans
    (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr))
  have hrB₂ : B₂ ≤ (r : ℝ) := (Nat.le_ceil B₂).trans
    (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
  have hr16 := le_trans (le_max_left _ _) hr; have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlog_ge : (10 ^ 13 : ℝ) ≤ Real.log (r : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos ((10 : ℝ) ^ 13)) hrB₁; rwa [Real.log_exp] at h1
  have hlog_le_sqrt : Real.log (r : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr_pos)
    rw [Real.log_sqrt hr_pos.le] at h1; linarith
  have hdiv_ge : (10 ^ 5 * (M : ℝ)) ^ 9 ≤ (r : ℝ) / Real.log (r : ℝ) := by
    have hsqrt_ge : 2 * (10 ^ 5 * (M : ℝ)) ^ 9 ≤ Real.sqrt (r : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hrB₂)
    have hlog_pos : (0 : ℝ) < Real.log (r : ℝ) := by linarith
    have hmul := mul_le_mul hsqrt_ge hlog_le_sqrt hlog_pos.le (by positivity)
    rw [le_div_iff₀ hlog_pos]; linarith [Real.mul_self_sqrt hr_pos.le]
  have hrpow : 10 ^ 5 * (M : ℝ) ≤ ((r : ℝ) / Real.log (r : ℝ)) ^ ((1 : ℝ) / 9) := by
    have h := Real.rpow_le_rpow (by positivity) hdiv_ge (by norm_num : (0 : ℝ) ≤ 1 / 9)
    have heq : 10 ^ 5 * (M : ℝ) = ((10 ^ 5 * (M : ℝ)) ^ (9 : ℕ) : ℝ) ^ ((1 : ℝ) / 9) := by
      rw [← Real.rpow_natCast (10 ^ 5 * (M : ℝ)) 9, ← Real.rpow_mul (by positivity)]; norm_num
    exact heq.trans_le h
  exact ⟨hr16, hlog_ge, by linarith⟩

private theorem log_le_six_rpow_sixth {n : ℕ} (hn : 16 ≤ n) :
    Real.log (n : ℝ) ≤ 6 * ((n : ℝ) ^ ((1 : ℝ) / 6)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) ^ ((1 : ℝ) / 6))
  rw [Real.log_rpow hn_pos] at h1; linarith

private theorem half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : (1 / 2 : ℝ) ≤ Real.log x := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 := Real.log_le_log (Real.exp_pos 1) (by nlinarith : Real.exp 1 ≤ x ^ 2)
  rw [Real.log_exp, Real.log_pow] at h1; norm_num at h1; linarith

private theorem half_le_log_log_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    (1 / 2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := half_le_log_of_two_le (log_pos_of_sixteen_le hn).le

private theorem log_two_bounds : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 < 1 := by
  have h2 := Real.log_lt_log (by norm_num)
    (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
  rw [Real.log_exp] at h2; exact ⟨half_le_log_of_two_le le_rfl, h2⟩

private theorem sqrt_log_div_log_log_le_of_dyadic {n r : ℕ} (hr : 16 ≤ r)
    (hn_lo : 2 ^ (r + 5) ≤ n) (hn_hi : n < 2 ^ (r + 6)) :
    Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      2 * Real.sqrt ((r : ℝ) / Real.log (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr16 : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog_ge2 := log_pos_of_sixteen_le hr; obtain ⟨hlog2_ge, hlog2_lt⟩ := log_two_bounds
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans Nat.one_le_two_pow hn_lo; positivity
  have hlogn_hi : Real.log (n : ℝ) ≤ 2 * (r : ℝ) := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
      exact_mod_cast le_trans hn_hi.le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h := (Real.log_le_log hn_pos hn_le).trans_eq (Real.log_pow 2 (2 * r))
    push_cast at h; nlinarith
  have hlogn_ge_sqrt : Real.sqrt (r : ℝ) ≤ Real.log (n : ℝ) := by
    have hn_ge : (2 : ℝ) ^ r ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn_lo
    have hlogn_lo : (r : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h := (Real.log_pow 2 r).symm.trans_le (Real.log_le_log (by positivity) hn_ge); nlinarith
    have hsq : Real.sqrt (r : ℝ) ≤ (r : ℝ) / 2 :=
      (Real.sqrt_le_sqrt (by nlinarith [hr16])).trans (Real.sqrt_sq (by positivity)).le
    linarith
  have hloglog_ge : (1 / 2 : ℝ) * Real.log (r : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hr_pos) hlogn_ge_sqrt
    rw [Real.log_sqrt hr_pos.le] at h1; linarith
  have hlogr_pos := lt_trans (by norm_num : (0 : ℝ) < 2) hlog_ge2; have hloglog_pos :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * Real.log (r : ℝ)) hloglog_ge
  have hdiv : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
      4 * ((r : ℝ) / Real.log (r : ℝ)) := by
    rw [div_le_iff₀ hloglog_pos]
    calc Real.log (n : ℝ) ≤ 2 * (r : ℝ) := hlogn_hi
      _ = (4 * ((r : ℝ) / Real.log (r : ℝ))) * ((1 / 2 : ℝ) * Real.log (r : ℝ)) := by
          field_simp [hlogr_pos.ne']; ring
      _ ≤ (4 * ((r : ℝ) / Real.log (r : ℝ))) * Real.log (Real.log (n : ℝ)) := by gcongr
  refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem asymptotic_dichotomy (le : LinearOrder UnitSquare) :
    (∀ N : ℕ, ∃ n ≥ N, ∃ S : Finset UnitSquare, S.card = n ∧ 2 ≤ n ∧
      (1 / 240000 : ℝ) * Real.sqrt (n : ℝ) ≤ @orderCost UnitSquare _ le S / tsp S) ∨
    (∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n ≥ N₀, ∃ S : Finset UnitSquare, S.card = n ∧
      C * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * tsp S ≤
        @orderCost UnitSquare _ le S) := by
  let CaseBFor : ℕ → Prop := fun M ↦
    ∃ S : Finset UnitSquare, 2 ≤ S.card ∧ (S.card : ℝ) ≤ 10 * (M : ℝ) ^ ((2 : ℝ) / 3) ∧
      (1 / 20000 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤ @orderCost UnitSquare _ le S / tsp S ∧
      (1 / 20000 : ℝ) * Real.sqrt (S.card : ℝ) ≤ @orderCost UnitSquare _ le S / tsp S
  by_cases hB_inf : ∀ M₀ : ℕ, ∃ M ≥ M₀, 180 ^ 2 < M ∧ 4 ∣ M ∧ CaseBFor M
  · left; intro N
    obtain ⟨M, hM_ge, hM, hM4, S₀, hcard2, hcardM23, hratioM, _⟩ :=
      hB_inf (max (N ^ 2) (180 ^ 2 + 1))
    have hN2_le_M : N ^ 2 ≤ M := le_trans (le_max_left _ _) hM_ge
    let n := max S₀.card N
    obtain ⟨S, hS_card, hord_ge, htsp_le⟩ := pad_finset_preserve_ratio le hcard2 (le_max_left _ _)
    have htsp₀_pos := tsp_pos_of_two_le_card hcard2
    have htsp_pos := tsp_pos_of_two_le_card (by rw [hS_card]; omega)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hN_le_M23 : (N : ℝ) ≤ 10 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
      have hN2_real : (N : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hN2_le_M
      have hN_le_sqrt : (N : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le hN2_real
      have hhalf_le : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) by positivity]
    have hn_le_M23 : (n : ℝ) ≤ 10 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [n]
      by_cases hsn : S₀.card ≤ N
      · rw [max_eq_right hsn]; exact hN_le_M23
      · rw [max_eq_left (Nat.le_of_not_le hsn)]; exact hcardM23
    have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ 4 * (M : ℝ) ^ ((1 : ℝ) / 3) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : (4 * (M : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = 16 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
        calc (4 * (M : ℝ) ^ ((1 : ℝ) / 3)) ^ 2
            = 16 * (((M : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ)) := by ring
          _ = 16 * (M : ℝ) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_natCast ((M : ℝ) ^ ((1 : ℝ) / 3)) 2,
                ← Real.rpow_mul (by positivity)]
              norm_num
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) by positivity]
    have hratio_pad : (1 / 60000 : ℝ) * ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤
        @orderCost UnitSquare _ le S / tsp S := by
      have h1 := (le_div_iff₀ htsp₀_pos).mp hratioM
      rw [le_div_iff₀ htsp_pos]; nlinarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) by positivity]
    refine ⟨n, le_max_right _ _, S, hS_card, by omega, ?_⟩
    linarith
  · right; push Not at hB_inf; rcases hB_inf with ⟨M₀, hnoB⟩
    let M := 4 * max M₀ (180 ^ 2 + 1)
    have hM_ge : M₀ ≤ M := (le_max_left M₀ _).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hM : 180 ^ 2 < M := lt_of_lt_of_le (by omega)
      ((le_max_right M₀ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hM4 : 4 ∣ M := ⟨max M₀ (180 ^ 2 + 1), rfl⟩; obtain ⟨r₀, hr₀⟩ := exists_r_threshold M
    let C : ℝ := 1 / (6 * 10 ^ 10 * (M : ℝ) ^ 5); have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    refine ⟨C, 2 ^ (r₀ + 5), by dsimp [C]; positivity, fun n hn ↦ ?_⟩
    have hn_pos := lt_of_lt_of_le (Nat.two_pow_pos _) hn; let k := Nat.log 2 n; let r := k - 5
    have hk_ge : r₀ + 5 ≤ k :=
      (Nat.log_pow (by norm_num) (r₀ + 5)).symm.trans_le (Nat.log_mono_right hn)
    have h2_lo : 2 ^ (r + 5) ≤ n :=
      (show 2 ^ (r + 5) = 2 ^ k by congr 1; omega) ▸ Nat.pow_log_le_self 2 (by omega)
    have h2_hi : n < 2 ^ (r + 6) :=
      (show 2 ^ (r + 6) = 2 ^ (k + 1) by congr 1; omega) ▸ Nat.lt_pow_succ_log_self (by norm_num) n
    obtain ⟨hr16, _, hM_bound⟩ := hr₀ r (by omega)
    rcases caseA_or_caseB le r M hM hM4 hM_bound with
      ⟨S₀, hcard2, hcard_le, hratio₀⟩ | hB
    · obtain ⟨S, hS_card, hord_ge, htsp_le⟩ :=
        pad_finset_preserve_ratio le hcard2 (le_trans hcard_le h2_lo)
      have htsp₀_pos := tsp_pos_of_two_le_card hcard2
      have htsp_pos := tsp_pos_of_two_le_card (by rw [hS_card]; omega)
      have hsqrt_M : (1 / (M : ℝ) ^ 5) * Real.sqrt ((r : ℝ) / Real.log (r : ℝ)) ≤
          Real.sqrt ((r : ℝ) / ((M : ℝ) ^ 9 * Real.log (r : ℝ))) := by
        have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        have h1 := pow_le_pow_right₀ hM_ge1 (show 9 ≤ 10 by norm_num)
        have hlog_pos := lt_trans (by norm_num : (0 : ℝ) < 2) (log_pos_of_sixteen_le hr16)
        have hM9_le : (M : ℝ) ^ 9 * Real.log (r : ℝ) ≤ ((M : ℝ) ^ 5) ^ 2 * Real.log (r : ℝ) := by
          nlinarith [show ((M : ℝ) ^ 5) ^ 2 = (M : ℝ) ^ 10 by ring]
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ r) (by positivity) hM9_le
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ) ^ 5),
          ← Real.sqrt_mul (by positivity),
          show (1 / (M : ℝ) ^ 5) ^ 2 * ((r : ℝ) / Real.log (r : ℝ)) =
            (r : ℝ) / (((M : ℝ) ^ 5) ^ 2 * Real.log (r : ℝ)) by ring]
        exact Real.sqrt_le_sqrt hdiv
      have hlog_cmp := sqrt_log_div_log_log_le_of_dyadic hr16 h2_lo h2_hi
      have h1 := (le_div_iff₀ htsp₀_pos).mp hratio₀; refine ⟨S, hS_card, ?_⟩
      have h2a : C * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * tsp S ≤
          C * (2 * Real.sqrt ((r : ℝ) / Real.log (r : ℝ))) * (3 * tsp S₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlog_cmp (by positivity)) htsp_le (tsp_nonneg S)
          (mul_nonneg (by positivity) (by positivity))
      have h2 : C * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * tsp S ≤
          (1 / 10 ^ 10 : ℝ) * ((1 / (M : ℝ) ^ 5) * Real.sqrt ((r : ℝ) / Real.log (r : ℝ))) *
            tsp S₀ := h2a.trans_eq (by dsimp [C]; ring)
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt_M (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 10)) (tsp_nonneg S₀)
      exact h2.trans (h3.trans (h1.trans hord_ge))
    · exact absurd hB (hnoB M hM_ge hM hM4)

/-- **Unconditional frequent lower bound (`main.tex`, Theorem 1.2 & Section 2, lines 228–232)**:
for every linear order `le` on `[0, 1]^2`, `∃ C > 0, ∀ N, ∃ n ≥ N, ∃ S, S.card = n ∧
C * √(log n / log log n) * tsp S ≤ orderCost S`. -/
theorem exists_frequently_orderRatio_lower_bound (le : LinearOrder UnitSquare) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N, ∃ S : Finset UnitSquare, S.card = n ∧
      C * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * tsp S ≤
        @orderCost UnitSquare _ le S := by
  rcases asymptotic_dichotomy le with hB | ⟨C, N₀, hC, hA⟩
  · refine ⟨1 / 480000, by norm_num, fun N ↦ ?_⟩
    obtain ⟨n, hn, S, hS_card, hn2, hratio⟩ := hB (max N 16)
    have hn16 := le_trans (le_max_right _ _) hn; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have htsp_pos := tsp_pos_of_two_le_card (by rw [hS_card]; exact hn2)
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hloglog_ge := half_le_log_log_of_sixteen_le hn16
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        2 * Real.sqrt (n : ℝ) := by
      have hdiv : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ 4 * (n : ℝ) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (Real.log (n : ℝ)))]
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h1 := (le_div_iff₀ htsp_pos).mp hratio
    refine ⟨n, le_trans (le_max_left _ _) hn, S, hS_card, ?_⟩
    have h2 : (1 / 480000 : ℝ) * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
        tsp S ≤ (1 / 480000 : ℝ) * (2 * Real.sqrt (n : ℝ)) * tsp S := by gcongr
    linarith
  · refine ⟨C, hC, fun N ↦ ⟨max N N₀, le_max_left _ _, hA (max N N₀) (le_max_right _ _)⟩⟩

private theorem sqrt_log_div_log_log_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos; interval_cases n <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Real.log_zero, Real.log_one,
      zero_div, le_refl]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonpos_of_nonneg_of_nonpos h2.le (Real.log_nonpos h2.le log_two_bounds.2.le)

private theorem exists_finset_card_unitSquare (n : ℕ) : ∃ S : Finset UnitSquare, S.card = n :=
  let h := exists_disjoint_finset_near ∅ ⟨centerPoint, by simp [centerPoint_def]; norm_num⟩
    n zero_lt_one; ⟨h.choose, h.choose_spec.1⟩

private theorem exists_small_n_bound
    (le : LinearOrder UnitSquare) (N₀ : ℕ) (C₁ : ℝ) (hC₁ : 0 < C₁) :
    ∃ C > (0 : ℝ), C ≤ C₁ ∧ ∀ n ≤ N₀, ∃ S : Finset UnitSquare, S.card = n ∧
      C * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * tsp S ≤
        @orderCost UnitSquare _ le S := by
  induction N₀ with
  | zero => exact ⟨C₁, hC₁, le_rfl, fun n hn ↦ ⟨∅, (Nat.eq_zero_of_le_zero hn).symm,
    by rw [Nat.eq_zero_of_le_zero hn]; simp [orderCost_nonneg]⟩⟩
  | succ m ih =>
    rcases ih with ⟨Cm, hCm, hCm_le, hm⟩; by_cases hm3 : m + 1 ≤ 2
    · refine ⟨Cm, hCm, hCm_le, fun n hn ↦ (Nat.le_succ_iff.mp hn).elim (hm n) ?_⟩
      rintro rfl; rcases exists_finset_card_unitSquare (m + 1) with ⟨S, hS⟩
      exact ⟨S, hS, by rw [sqrt_log_div_log_log_zero_of_le_two hm3]; simp [orderCost_nonneg]⟩
    · push Not at hm3; rcases exists_finset_card_unitSquare (m + 1) with ⟨S, hS⟩
      have hord : tsp S ≤ @orderCost UnitSquare _ le S :=
        tsp_le_pathCost_of_nodup (nodup_sortWith le S) (fun x hx ↦ (mem_sortWith le S x).mpr hx)
      let sq := Real.sqrt (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (Real.log ((m + 1 : ℕ) : ℝ)))
      let c_step : ℝ := 1 / (sq + 1); have hc_step_pos : 0 < c_step := by positivity
      refine ⟨min Cm c_step, lt_min hCm hc_step_pos, (min_le_left _ _).trans hCm_le, fun n hn ↦ ?_⟩
      rcases Nat.le_succ_iff.mp hn with hle | rfl
      · rcases hm n hle with ⟨Sn, hSn, hcost_n⟩
        have hnn := mul_nonneg
          (Real.sqrt_nonneg (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) (tsp_nonneg Sn)
        exact ⟨Sn, hSn, le_trans (by nlinarith [min_le_left Cm c_step]) hcost_n⟩
      · have hsq_nn : 0 ≤ sq := Real.sqrt_nonneg _
        have hle1 : min Cm c_step * sq ≤ 1 := by
          have : c_step * sq ≤ 1 := by
            dsimp [c_step]; rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
          nlinarith [min_le_right Cm c_step]
        exact ⟨S, hS, (mul_le_mul_of_nonneg_right hle1 (tsp_nonneg S)).trans
          ((one_mul (tsp S)).le.trans hord)⟩

/-- **Theorem 1.2 (`main.tex`, lines 122–128)**: for every linear order `le` on `[0, 1]^2`,
`∃ C > 0, ∀ n, ∃ S, S.card = n ∧ C * √(log n / log log n) * tsp S ≤ orderCost S`,
proved unconditionally under standard Lean axioms. -/
theorem main_theorem (le : LinearOrder UnitSquare) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ∃ S : Finset UnitSquare, S.card = n ∧
      C * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * tsp S ≤
        @orderCost UnitSquare _ le S := by
  rcases asymptotic_dichotomy le with hB | ⟨C₁, N₀, hC₁, hA⟩
  · rcases erschler_mitrofanov_order_gap le with ⟨C₀, hC₀, hlog_ub⟩ | ⟨c₀, hc₀, hlin_lb⟩
    · exfalso
      obtain ⟨n, hn, S, hS_card, hn2, hratio⟩ := hB (max 16 (Nat.ceil ((1440000 * C₀) ^ 4) + 1))
      have hn16 := le_trans (le_max_left _ _) hn; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_cbrt := log_le_six_rpow_sixth hn16
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      have h1 : (1440000 * C₀) ^ 4 < (n : ℝ) := by
        have hnc : ((Nat.ceil ((1440000 * C₀) ^ 4) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hn
        push_cast at hnc; linarith [Nat.le_ceil ((1440000 * C₀) ^ 4)]
      have hn_big : 1440000 * C₀ < (n : ℝ) ^ ((1 : ℝ) / 4) := by
        have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 4)
        rw [← Real.rpow_natCast (1440000 * C₀) 4, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2; exact h2
      have hsq : ((n : ℝ) ^ ((1 : ℝ) / 4)) * ((n : ℝ) ^ ((1 : ℝ) / 4)) = Real.sqrt (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
      have hnn4 : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hC_lt : C₀ * Real.log (n : ℝ) < (1 / 240000 : ℝ) * Real.sqrt (n : ℝ) := by
        nlinarith
      linarith [@div_le_orderRatio UnitSquare inferInstance le n S (by omega), hlog_ub n hn2]
    · obtain ⟨C, hC, hC_le, hsm⟩ := exists_small_n_bound le 16 (c₀ / 30) (by positivity)
      refine ⟨C, hC, fun n ↦ (le_or_gt n 16).elim (hsm n) fun hn16 ↦ ?_⟩
      have hlin := hlin_lb n (by omega); have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlt : (c₀ / 2) * (n : ℝ) < @orderRatio UnitSquare inferInstance le n := by nlinarith
      rcases exists_lt_of_lt_csSup (@orderRatio_set_nonempty UnitSquare inferInstance le n)
        hlt with ⟨_, ⟨S₀, hS₀_card, rfl⟩, hS₀_gt⟩
      have hS₀_card2 : 2 ≤ S₀.card := by
        by_contra hlt2; push Not at hlt2
        have hord0 : @orderCost UnitSquare _ le S₀ = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S₀.card ≤ 1) with h0 | h1
          · rw [Finset.card_eq_zero.mp h0]; simp [orderCost_def]
          · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩; simp [orderCost_def]
        rw [hord0, zero_div] at hS₀_gt; nlinarith
      obtain ⟨S, hS_card, hord_ge, htsp_le⟩ := pad_finset_preserve_ratio le hS₀_card2 hS₀_card
      have htsp₀_pos := tsp_pos_of_two_le_card hS₀_card2
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hloglog_ge := half_le_log_log_of_sixteen_le (by omega : 16 ≤ n)
      have hdiv : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (5 * (n : ℝ)) ^ 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (Real.log (n : ℝ)))]
        nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
      have hsqrt_le := (Real.sqrt_le_sqrt hdiv).trans (Real.sqrt_sq (by positivity)).le
      have h1 := (le_div_iff₀ htsp₀_pos).mp hS₀_gt.le
      have h2 : C * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) * tsp S ≤
          (c₀ / 30) * (5 * (n : ℝ)) * (3 * tsp S₀) := by gcongr; exact tsp_nonneg S
      exact ⟨S, hS_card, h2.trans (by linarith)⟩
  · obtain ⟨C, hC, hC_le, hsm⟩ := exists_small_n_bound le N₀ C₁ hC₁
    refine ⟨C, hC, fun n ↦ (le_or_gt n N₀).elim (hsm n) fun hn ↦ ?_⟩
    rcases hA n (le_of_lt hn) with ⟨S, hS, hcost⟩
    have hnn := mul_nonneg
      (Real.sqrt_nonneg (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) (tsp_nonneg S)
    exact ⟨S, hS, le_trans (by nlinarith) hcost⟩

/-! ### Counterexample lemmas for Formalization Notes -/

/-- **Counterexample 1 (`main.tex`, Section 3, Lemma 3.1, lines 319–374)**: at the
literal upper index `i = M^2` (`M > 180^2`), the radial lower bound `(1/4) sec(2π/M)^(M^2)`
exceeds `1` (hence exceeds the circumradius `√2 / 2`, the maximum distance from `(1/2, 1/2)`
inside `[0, 1]^2`, as well as the inradius `1/2`).
Truncating at `K = ⌊M^2 / 50⌋` (`spiralChainLength M`) keeps all chain points in `[0, 1]^2`. -/
theorem spiral_radius_exceeds_half_at_sq {M : ℕ} (hM : 180 ^ 2 < M) :
    (1 : ℝ) < (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / (M : ℝ))) ^ (-(M ^ 2 : ℤ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let δ := 2 * Real.pi / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by rw [div_le_one hM_pos]; linarith
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by rw [div_lt_div_iff₀ hM_pos (by norm_num)]; nlinarith [Real.pi_pos]⟩
  have hcos_bd := abs_le.mp (Real.cos_bound (x := δ) (by rw [abs_le]; exact ⟨by linarith, hδ_le1⟩))
  have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
  have h4_le : |δ| ^ 4 ≤ δ ^ 2 := by
    rw [abs_of_nonneg hδ_pos.le]; nlinarith [sq_nonneg δ, show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring]
  have hcos_hi : Real.cos δ ≤ 1 - 16 / (M : ℝ) ^ 2 := by
    have h1 : (5 / 12 : ℝ) * δ ^ 2 = ((5 / 3 : ℝ) * Real.pi ^ 2) / (M : ℝ) ^ 2 := by
      simp only [δ]; ring
    have hpi_sq : (16 : ℝ) ≤ (5 / 3 : ℝ) * Real.pi ^ 2 := by nlinarith
    have h2 : (16 : ℝ) / (M : ℝ) ^ 2 ≤ ((5 / 3 : ℝ) * Real.pi ^ 2) / (M : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hpi_sq (sq_nonneg (M : ℝ))
    linarith [hcos_bd.2]
  have hpow_pos : 0 < Real.cos δ ^ (M ^ 2) := pow_pos hcos_pos _
  have hpow_lt : Real.cos δ ^ (M ^ 2) < 1 / 4 := by
    have hexp_le : Real.cos δ ≤ Real.exp (-16 / (M : ℝ) ^ 2) := by
      have := Real.add_one_le_exp (-16 / (M : ℝ) ^ 2)
      linarith [show -16 / (M : ℝ) ^ 2 + 1 = 1 - 16 / (M : ℝ) ^ 2 by ring]
    have hpow_exp : Real.cos δ ^ (M ^ 2) ≤ Real.exp (-16) := by
      calc Real.cos δ ^ (M ^ 2) ≤ (Real.exp (-16 / (M : ℝ) ^ 2)) ^ (M ^ 2) :=
            pow_le_pow_left₀ hcos_pos.le hexp_le _
        _ = Real.exp (((M ^ 2 : ℕ) : ℝ) * (-16 / (M : ℝ) ^ 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-16) := by
            congr 1; push_cast; field_simp [hM_pos.ne']
    have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp16 : (4 : ℝ) < Real.exp 16 := by
      calc (4 : ℝ) < 2 ^ 16 := by norm_num
        _ < (Real.exp 1) ^ 16 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    have hinv_exp : Real.exp (-16) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 16) (by norm_num)]; linarith
    linarith
  rw [zpow_neg]
  norm_cast
  have hinv : 4 < (Real.cos δ ^ (M ^ 2))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hpow_pos]; linarith
  linarith

/-- **Counterexample 2 (`main.tex`, Sections 1–2, lines 83–88 & 235–240)**: for path TSP (`n - 1`
edges), every linear order `le` on `UnitSquare` and every `n ≥ 2` satisfies
`orderRatio UnitSquare n ≤ n - 1 < n`, so the linear branch of the order-gap dichotomy has
slope `< 1` rather than literal equality `OR_≤(n) = n`. -/
theorem orderRatio_le_pred (le : LinearOrder UnitSquare) {n : ℕ} (hn : 2 ≤ n) :
    @orderRatio UnitSquare inferInstance le n ≤ (n : ℝ) - 1 := by
  let _ : LinearOrder UnitSquare := le
  apply csSup_le (orderRatio_set_nonempty UnitSquare n)
  rintro r ⟨S, hcard, rfl⟩
  by_cases hS2 : S.card ≤ 1
  · have hord0 : @orderCost UnitSquare _ le S = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS2 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]; simp [orderCost_def]
      · rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩; simp [orderCost_def]
    rw [hord0, zero_div]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · push Not at hS2
    have htsp_pos : 0 < tsp S := tsp_pos_of_two_le_card hS2
    rw [div_le_iff₀ htsp_pos]
    have hlen_le : ∀ L : List UnitSquare, (∀ x ∈ L, x ∈ S) →
        pathCost L ≤ ((L.length - 1 : ℕ) : ℝ) * tsp S := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hmem
        cases xs with
        | nil => simp
        | cons y ys =>
          rw [pathCost_cons_cons]
          have hx := hmem x (List.mem_cons_self ..)
          have hy := hmem y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have ih_ys := ih (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
          simp only [List.length_cons, Nat.add_sub_cancel] at ih_ys ⊢
          have hd := dist_le_tsp hx hy
          have hcast : ((ys.length + 1 : ℕ) : ℝ) = ((ys.length : ℕ) : ℝ) + 1 := by push_cast; ring
          calc
            dist x y + pathCost (y :: ys) ≤ tsp S + (ys.length : ℝ) * tsp S :=
              add_le_add hd ih_ys
            _ = ((ys.length : ℝ) + 1) * tsp S := by ring
            _ = ((ys.length + 1 : ℕ) : ℝ) * tsp S := by rw [← hcast]
    have hord := hlen_le (sortWith le S) (fun x hx ↦ (mem_sortWith le S x).mp hx)
    have hlen_eq : (sortWith le S).length = S.card := by
      unfold sortWith; exact Finset.length_sort _
    rw [hlen_eq] at hord
    have hcard_le : ((S.card - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : S.card - 1 ≤ n - 1 := by omega
      have h2 : ((S.card - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (show 1 ≤ n by omega)
      linarith
    exact hord.trans (mul_le_mul_of_nonneg_right hcard_le htsp_pos.le)

/-! ### Non-vacuity witnesses -/

private def isDyadicCenter (k : ℕ) (x : UnitSquare) : Prop :=
  ∃ Q : DyadicSquare k,
    x.1 0 = ((Q.a.1 : ℝ) + 1 / 2) * dyadicSide k ∧
    x.1 1 = ((Q.b.1 : ℝ) + 1 / 2) * dyadicSide k

private noncomputable def centerRank (r : ℕ) (x : UnitSquare) : ℕ := by
  classical
  exact if h : ∃ k ≤ r, isDyadicCenter k x then Nat.find h else r + 1

private theorem dyadicCenter_coord_ne_of_lt {k' k : ℕ} (hkk : k' < k)
    (a' : Fin (2 ^ k')) (a : Fin (2 ^ k)) :
    ((a'.1 : ℝ) + 1 / 2) * dyadicSide k' ≠ ((a.1 : ℝ) + 1 / 2) * dyadicSide k := by
  intro heq
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h2k'_ne : (2 : ℝ) ^ k' ≠ 0 := by positivity
  have hmul : (((a'.1 : ℝ) + 1 / 2) * dyadicSide k') * (2 * (2 : ℝ) ^ k) =
      (((a.1 : ℝ) + 1 / 2) * dyadicSide k) * (2 * (2 : ℝ) ^ k) :=
    congrArg (· * (2 * (2 : ℝ) ^ k)) heq
  have hrhs : (((a.1 : ℝ) + 1 / 2) * dyadicSide k) * (2 * (2 : ℝ) ^ k) =
      ((2 * a.1 + 1 : ℕ) : ℝ) := by
    rw [dyadicSide_eq_inv_pow]; push_cast; field_simp [h2k_ne]
  have hk_split : (2 : ℝ) ^ k = (2 : ℝ) ^ k' * (2 : ℝ) ^ (k - k') := by
    rw [← pow_add, Nat.add_sub_cancel' hkk.le]
  have hlhs : (((a'.1 : ℝ) + 1 / 2) * dyadicSide k') * (2 * (2 : ℝ) ^ k) =
      (((2 * a'.1 + 1) * 2 ^ (k - k') : ℕ) : ℝ) := by
    rw [dyadicSide_eq_inv_pow, hk_split]; push_cast; field_simp [h2k'_ne]
  rw [hlhs, hrhs] at hmul
  have hnat : (2 * a'.1 + 1) * 2 ^ (k - k') = 2 * a.1 + 1 := Nat.cast_injective hmul
  have hpow : 2 ^ (k - k') = 2 * 2 ^ (k - k' - 1) := by
    conv_lhs => rw [show k - k' = (k - k' - 1) + 1 by omega, pow_succ, mul_comm]
  have heven : 2 * ((2 * a'.1 + 1) * 2 ^ (k - k' - 1)) = 2 * a.1 + 1 := by
    rw [hpow] at hnat; linarith
  omega

private theorem centerRank_eq_of_isDyadicCenter {r k : ℕ} (hk : k ≤ r) {x : UnitSquare}
    (hx : isDyadicCenter k x) : centerRank r x = k := by
  classical
  have hex : ∃ j ≤ r, isDyadicCenter j x := ⟨k, hk, hx⟩
  have hval : centerRank r x = Nat.find hex := by
    unfold centerRank
    exact dite_eq_left hex
  rw [hval]
  have hle : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk, hx⟩
  by_contra hne
  have hlt : Nat.find hex < k := lt_of_le_of_ne hle hne
  rcases (Nat.find_spec hex).2 with ⟨Q', hQ'0, -⟩
  rcases hx with ⟨Q, hQ0, -⟩
  exact dyadicCenter_coord_ne_of_lt hlt Q'.a Q.a (hQ'0.symm.trans hQ0)

private theorem lt_centerRank_of_mem_open_ne_mid {r k : ℕ} (hk : k ≤ r)
    (Q : DyadicSquare k) {q : UnitSquare}
    (hlo : (Q.a.1 : ℝ) * dyadicSide k < q.1 0)
    (hhi : q.1 0 < ((Q.a.1 : ℝ) + 1) * dyadicSide k)
    (hmid : q.1 0 ≠ ((Q.a.1 : ℝ) + 1 / 2) * dyadicSide k) :
    k < centerRank r q := by
  classical
  by_contra hnot
  have hle : centerRank r q ≤ k := not_lt.mp hnot
  by_cases hex : ∃ j ≤ r, isDyadicCenter j q
  · have hval : centerRank r q = Nat.find hex := by unfold centerRank; exact dite_eq_left hex
    set k' := Nat.find hex
    have hk'_le : k' ≤ k := hval ▸ hle
    rcases (Nat.find_spec hex).2 with ⟨Q', hQ'0, -⟩
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := h2k_pos.ne'
    have hlo' : (Q.a.1 : ℝ) < q.1 0 * (2 : ℝ) ^ k := by
      have h := mul_lt_mul_of_pos_right hlo h2k_pos
      rwa [dyadicSide_eq_inv_pow, mul_one_div, div_mul_cancel₀ _ h2k_ne] at h
    have hhi' : q.1 0 * (2 : ℝ) ^ k < ((Q.a.1 + 1 : ℕ) : ℝ) := by
      have h := mul_lt_mul_of_pos_right hhi h2k_pos
      rw [dyadicSide_eq_inv_pow, mul_one_div, div_mul_cancel₀ _ h2k_ne] at h
      simpa using h
    rcases lt_or_eq_of_le hk'_le with hlt | rfl
    · have h2k'_ne : (2 : ℝ) ^ k' ≠ 0 := by positivity
      have hk_split : (2 : ℝ) ^ k = (2 : ℝ) ^ k' * (2 * (2 : ℝ) ^ (k - k' - 1)) := by
        rw [← pow_succ', ← pow_add, show k' + (k - k' - 1 + 1) = k by omega]
      have hq_nat : q.1 0 * (2 : ℝ) ^ k = (((2 * Q'.a.1 + 1) * 2 ^ (k - k' - 1) : ℕ) : ℝ) := by
        rw [hQ'0, dyadicSide_eq_inv_pow, hk_split]; push_cast; field_simp [h2k'_ne]; ring
      rw [hq_nat] at hlo' hhi'
      have h1 : Q.a.1 < (2 * Q'.a.1 + 1) * 2 ^ (k - k' - 1) := Nat.cast_lt.mp hlo'
      have h2 : (2 * Q'.a.1 + 1) * 2 ^ (k - k' - 1) < Q.a.1 + 1 := Nat.cast_lt.mp hhi'
      omega
    · have hq_eq : q.1 0 * (2 : ℝ) ^ k' = (Q'.a.1 : ℝ) + 1 / 2 := by
        rw [hQ'0, dyadicSide_eq_inv_pow, mul_one_div, div_mul_cancel₀ _ h2k_ne]
      rw [hq_eq] at hlo' hhi'
      have h1 : Q.a.1 < Q'.a.1 + 1 :=
        Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
      have h2 : Q'.a.1 < Q.a.1 + 1 :=
        Nat.cast_lt (α := ℝ).mp (by push_cast at hhi' ⊢; linarith)
      have ha_eq : Q'.a.1 = Q.a.1 := by omega
      exact hmid (by rw [hQ'0, ha_eq])
  · have hval : centerRank r q = r + 1 := by unfold centerRank; exact dite_eq_right hex
    omega

private theorem mem_Icc_of_memDyadicSquareR {t : ℕ} {Q : DyadicSquare t}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : memDyadicSquareR Q x) :
    x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hs := dyadicSide_pos t
  have ha : (Q.a.1 : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast Q.a.2
  have hb : (Q.b.1 : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast Q.b.2
  have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rcases hx with ⟨hx₀, hx₁, hy₀, hy₁⟩
  refine ⟨⟨le_trans (by positivity) hx₀, hx₁.trans ?_⟩,
    ⟨le_trans (by positivity) hy₀, hy₁.trans ?_⟩⟩
  · rw [dyadicSide_eq_inv_pow, mul_one_div, div_le_one h2t]; exact ha
  · rw [dyadicSide_eq_inv_pow, mul_one_div, div_le_one h2t]; exact hb

/-- **Non-vacuity witness for `BacktrackChoice`**: for every `M`, scale `r`, and
`0 < l ≤ 1 / 4`, `0 < w ≤ 1 / 4`, there exists a linear order `le` on `UnitSquare` admitting a
`BacktrackChoice M r le l w`. -/
theorem exists_backtrackChoice (M r : ℕ) {l w : ℝ}
    (hl₀ : 0 < l) (hl : l ≤ 1 / 4) (hw₀ : 0 < w) (hw : w ≤ 1 / 4) :
    ∃ le : LinearOrder UnitSquare, Nonempty (BacktrackChoice M r le l w) := by
  let le : LinearOrder UnitSquare :=
    LinearOrder.lift'
      (fun x : UnitSquare ↦ toLex (centerRank r x, toLex (x.1 0, x.1 1)))
      (fun x y h ↦ by
        have h2 : toLex (x.1 0, x.1 1) = toLex (y.1 0, y.1 1) :=
          congrArg (fun z : ℕ ×ₗ (ℝ ×ₗ ℝ) ↦ (ofLex z).2) h
        have h0 : x.1 0 = y.1 0 := congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).1) h2
        have h1 : x.1 1 = y.1 1 := congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).2) h2
        ext i; fin_cases i <;> assumption)
  have hgrid0 : gridAngle M 0 = 0 := by simp [gridAngle_def, ZMod.val_zero]
  have htan0 : ∀ x : EuclideanSpace ℝ (Fin 2), tangentCoord (gridAngle M 0) x = x 0 := by
    intro x; simp [tangentCoord_def, hgrid0]
  have hnorm0 : ∀ x : EuclideanSpace ℝ (Fin 2), normalCoord (gridAngle M 0) x = x 1 := by
    intro x; simp [normalCoord_def, hgrid0]
  refine ⟨le, (nonempty_backtrackChoice_iff M r le l w).mpr fun k hk Q ↦ ?_⟩
  let s := dyadicSide k
  have hs : 0 < s := dyadicSide_pos k
  let px : ℝ := ((Q.a.1 : ℝ) + 1 / 2) * s
  let py : ℝ := ((Q.b.1 : ℝ) + 1 / 2) * s
  have hp_memR : memDyadicSquareR Q !₂[px, py] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [px, py, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> nlinarith
  have hp_icc := mem_Icc_of_memDyadicSquareR hp_memR
  let p : UnitSquare := mkUnitSquare px py (by simpa using hp_icc.1) (by simpa using hp_icc.2)
  have hp0 : p.1 0 = px := mkUnitSquare_coe_zero _ _ _ _
  have hp1 : p.1 1 = py := mkUnitSquare_coe_one _ _ _ _
  have hp_mem : memDyadicSquare Q p := by
    rw [memDyadicSquare_def, hp0, hp1]
    exact ⟨by dsimp only [px]; nlinarith, by dsimp only [px]; nlinarith,
      by dsimp only [py]; nlinarith, by dsimp only [py]; nlinarith⟩
  have hrect₁_in : ∀ x : EuclideanSpace ℝ (Fin 2),
      tangentCoord (gridAngle M 0) x - tangentCoord (gridAngle M 0) p.1 ∈
        Set.Icc (s / 8) (s / 8 + s * l) ∧
      |normalCoord (gridAngle M 0) x - py| ≤ s * w →
      memDyadicSquareR Q x ∧ (Q.a.1 : ℝ) * s < x 0 ∧ x 0 < ((Q.a.1 : ℝ) + 1) * s ∧ x 0 ≠ px := by
    intro x ⟨ht, hn⟩
    rw [htan0, htan0, hp0] at ht
    rw [hnorm0, abs_le] at hn
    refine ⟨⟨by dsimp only [px] at ht; nlinarith [ht.1, hl₀],
        by dsimp only [px] at ht; nlinarith [ht.2, hl],
        by dsimp only [py] at hn; nlinarith [hn.1, hw],
        by dsimp only [py] at hn; nlinarith [hn.2, hw]⟩,
      by dsimp only [px] at ht; nlinarith [ht.1],
      by dsimp only [px] at ht; nlinarith [ht.2, hl],
      by dsimp only [px] at ht ⊢; linarith [ht.1]⟩
  have hrect₂_in : ∀ x : EuclideanSpace ℝ (Fin 2),
      tangentCoord (gridAngle M 0) x - tangentCoord (gridAngle M 0) p.1 ∈
        Set.Icc (-(s / 8) - s * l) (-(s / 8)) ∧
      |normalCoord (gridAngle M 0) x - py| ≤ s * w →
      memDyadicSquareR Q x ∧ (Q.a.1 : ℝ) * s < x 0 ∧ x 0 < ((Q.a.1 : ℝ) + 1) * s ∧ x 0 ≠ px := by
    intro x ⟨ht, hn⟩
    rw [htan0, htan0, hp0] at ht
    rw [hnorm0, abs_le] at hn
    refine ⟨⟨by dsimp only [px] at ht; nlinarith [ht.1, hl],
        by dsimp only [px] at ht; nlinarith [ht.2, hl₀],
        by dsimp only [py] at hn; nlinarith [hn.1, hw],
        by dsimp only [py] at hn; nlinarith [hn.2, hw]⟩,
      by dsimp only [px] at ht; nlinarith [ht.1, hl],
      by dsimp only [px] at ht; nlinarith [ht.2],
      by dsimp only [px] at ht ⊢; linarith [ht.2]⟩
  have hp_rank : centerRank r p = k := centerRank_eq_of_isDyadicCenter hk ⟨Q, hp0, hp1⟩
  let bt : Backtrack M le (s * l) (s * w) :=
    { p := p, angleIdx := 0, offset := py,
      p_near_line := by rw [hnorm0, hp1, sub_self, abs_zero]; positivity,
      gap₁ := s / 8, gap₂ := s / 8,
      gap₁_pos := by positivity, gap₂_pos := by positivity,
      rect₁_sub_unitSquare := fun x hx ↦ mem_Icc_of_memDyadicSquareR (hrect₁_in x hx).1,
      rect₂_sub_unitSquare := fun x hx ↦ mem_Icc_of_memDyadicSquareR (hrect₂_in x hx).1,
      backtrack_order := fun q hq ↦ by
        have hq_geom : (Q.a.1 : ℝ) * s < q.1 0 ∧ q.1 0 < ((Q.a.1 : ℝ) + 1) * s ∧ q.1 0 ≠ px := by
          rcases hq.1 with ht₁ | ht₂
          · exact (hrect₁_in q.1 ⟨ht₁, hq.2⟩).2
          · exact (hrect₂_in q.1 ⟨ht₂, hq.2⟩).2
        have hlt_rank : centerRank r p < centerRank r q := by
          rw [hp_rank]
          exact lt_centerRank_of_mem_open_ne_mid hk Q hq_geom.1 hq_geom.2.1 hq_geom.2.2
        exact Prod.Lex.lt_iff.mpr (Or.inl hlt_rank) }
  exact ⟨bt, hp_mem, fun x hx ↦ (hrect₁_in x hx).1, fun x hx ↦ (hrect₂_in x hx).1⟩

/-- **Non-vacuity witness for `backtrack_ratio_of_sigma_gt`**: there exist parameters
`(M, r, c, l, w)`, a linear order `le`, an oriented line `L`, and a `BacktrackChoice`
jointly satisfying all hypotheses of `backtrack_ratio_of_sigma_gt`. -/
theorem exists_backtrack_ratio_witness :
    ∃ (M r c : ℕ) (l w : ℝ) (le : LinearOrder UnitSquare) (L : OrientedLine M)
      (choice : BacktrackChoice M r le l w),
      0 < w ∧ w < l ∧ l ≤ 1 ∧ 1 ≤ c ∧
      badSigma L r c choice >
        37440 / w + 34560 * (r : ℝ) / ((c : ℝ) * (2 : ℝ) ^ c) := by
  obtain ⟨le, ⟨choice⟩⟩ :=
    exists_backtrackChoice 1 (10 ^ 9) (l := 1 / 4) (w := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, L, hL⟩ :=
    exists_good_line (c := 25) (by norm_num) (by norm_num) (by norm_num) choice
  refine ⟨1, 10 ^ 9, 25, 1 / 4, 1 / 8, le, L, choice,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hnum : (37440 : ℝ) / (1 / 8 : ℝ) +
      34560 * ((10 ^ 9 : ℕ) : ℝ) / ((25 : ℝ) * (2 : ℝ) ^ 25) <
      ((10 ^ 9 : ℕ) : ℝ) * (1 / 8 : ℝ) / (12 * (25 : ℝ) * (1 : ℝ)) := by
    norm_num
  linarith [hL]

end Papers.arxiv_2412_16448
