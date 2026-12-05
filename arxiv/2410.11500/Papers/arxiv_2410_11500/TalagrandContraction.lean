module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500 (IT2026_Transformerv6.tex; metadata v1),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11500.GeneralizationBounds

/-!
# Talagrand Contraction and `[CLS]` Transformer Feature Reduction

Formalization of Talagrand's Rademacher contraction inequality and the single-head `[CLS]`
Transformer Rademacher reduction in Section V-A of Lan V. Truong,
*"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v1`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **Talagrand Rademacher contraction (`talagrand_rademacher_contraction`)**: proves the
   expected-supremum contraction inequality for $L$-Lipschitz families over Rademacher signs.
2. **`[CLS]` Transformer Rademacher contraction (`cls_transformer_rademacher_le_signed_feature`)**:
   reduces the empirical Rademacher complexity of `singleHeadTransformerClass` to $2 B_w B_{W_c}
   L_\sigma B_{W_v}$ times that of the signed softmax feature class.

## Main declarations

- `Papers.«arxiv-2410.11500».talagrand_rademacher_contraction`
- `Papers.«arxiv-2410.11500».cls_transformer_rademacher_le_signed_feature`

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section V-A (`thm:main` proof, Eq. 43 `\label{matge0}`, lines 1444–1473):
    `talagrand_rademacher_contraction`, `cls_transformer_rademacher_le_signed_feature`.

## Formalization Notes

See `Papers/arxiv-2410.11500/README.md` (`## Formalization Notes`) for compiled-source
discrepancies documented with counterexamples and sharp repaired statements (`B_{W_v}` vs
`B_{W_c}` and `rowL1LInfNorm`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_11500

section TalagrandContraction

private lemma expect_fin_units_classical {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin n); 𝔼 ε : Fin n → ℤˣ, f ε) = 𝔼 ε : Fin n → ℤˣ, f ε :=
  congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect f) (by ext; simp)

private def consUnitsEquiv (n : ℕ) : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) where
  toFun p := Fin.cons p.1 p.2
  invFun ε := (ε 0, fun i ↦ ε i.succ)
  left_inv p := by rcases p with ⟨s, ε'⟩; ext <;> simp
  right_inv ε := by ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma expect_fin_units_succ {n : ℕ} (F : (Fin (n + 1) → ℤˣ) → ℝ) :
    (𝔼 ε : Fin (n + 1) → ℤˣ, F ε) =
      (1 / 2 : ℝ) * ((𝔼 ε' : Fin n → ℤˣ, F (Fin.cons 1 ε')) +
        (𝔼 ε' : Fin n → ℤˣ, F (Fin.cons (-1) ε'))) := by
  rw [← Fintype.expect_equiv (consUnitsEquiv n) _ _ (fun _ ↦ rfl),
    Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
  simp only [consUnitsEquiv, Equiv.coe_fn_mk]
  have hcard : (Fintype.card (ℤˣ × (Fin n → ℤˣ)) : ℝ) =
      2 * (Fintype.card (Fin n → ℤˣ) : ℝ) := by
    rw [Fintype.card_prod, show Fintype.card ℤˣ = 2 by decide, Nat.cast_mul, Nat.cast_ofNat]
  rw [hcard, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  ring

private lemma iSup_add_le_iSup_add_lipschitz {ι : Type*} [Nonempty ι] {L : ℝ} (hL : 0 ≤ L)
    (c x y : ι → ℝ) {Mc Mx My : ℝ}
    (hc : ∀ u : ι, |c u| ≤ Mc) (hx : ∀ u : ι, |x u| ≤ Mx) (_hy : ∀ u : ι, |y u| ≤ My)
    (hlip : ∀ u v : ι, |y u - y v| ≤ L * |x u - x v|) :
    (⨆ u : ι, (c u + y u)) + (⨆ v : ι, (c v - y v)) ≤
      (⨆ u : ι, (c u + L * x u)) + (⨆ v : ι, (c v - L * x v)) := by
  have hbdd1 : BddAbove (Set.range fun u : ι ↦ c u + L * x u) :=
    ⟨Mc + L * Mx, by
      rintro _ ⟨u, rfl⟩; dsimp only
      exact add_le_add ((le_abs_self _).trans (hc u))
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hx u)) hL)⟩
  have hbdd2 : BddAbove (Set.range fun v : ι ↦ c v - L * x v) :=
    ⟨Mc + L * Mx, by
      rintro _ ⟨v, rfl⟩; dsimp only; rw [sub_eq_add_neg]
      exact add_le_add ((le_abs_self _).trans (hc v))
        (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hx v)) hL)⟩
  have hpair : ∀ u v : ι,
      (c u + y u) + (c v - y v) ≤
        (⨆ u' : ι, (c u' + L * x u')) + (⨆ v' : ι, (c v' - L * x v')) := by
    intro u v
    rcases le_total (x v) (x u) with hxu | hxv
    · have hlip_uv : y u - y v ≤ L * (x u - x v) := by
        have h1 := (le_abs_self (y u - y v)).trans (hlip u v)
        rwa [abs_of_nonneg (sub_nonneg.mpr hxu)] at h1
      exact (by linarith : (c u + y u) + (c v - y v) ≤ (c u + L * x u) + (c v - L * x v)).trans
        (add_le_add (le_ciSup hbdd1 u) (le_ciSup hbdd2 v))
    · have hlip_vu : y u - y v ≤ L * (x v - x u) := by
        have h1 := (neg_le_abs (y v - y u)).trans (hlip v u)
        rw [abs_of_nonneg (sub_nonneg.mpr hxv), neg_sub] at h1; exact h1
      exact (by linarith : (c u + y u) + (c v - y v) ≤ (c v + L * x v) + (c u - L * x u)).trans
        (add_le_add (le_ciSup hbdd1 v) (le_ciSup hbdd2 u))
  have hstep1 : ∀ v : ι,
      (⨆ u : ι, (c u + y u)) ≤
        ((⨆ u' : ι, (c u' + L * x u')) + (⨆ v' : ι, (c v' - L * x v'))) - (c v - y v) := fun v ↦
    ciSup_le fun u ↦ le_sub_iff_add_le.mpr (hpair u v)
  have hstep2 : (⨆ v : ι, (c v - y v)) ≤
      ((⨆ u' : ι, (c u' + L * x u')) + (⨆ v' : ι, (c v' - L * x v'))) -
        (⨆ u : ι, (c u + y u)) :=
    ciSup_le fun v ↦ le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp (hstep1 v))
  linarith

private lemma expect_iSup_rademacher_contraction_drift {ι : Type*} [Nonempty ι] {n : ℕ}
    {L : ℝ} (hL : 0 ≤ L) (h : ι → ℝ) (hh : ∃ Mh : ℝ, ∀ u : ι, |h u| ≤ Mh)
    (a b : Fin n → ι → ℝ) (hbdd : ∃ M : ℝ, ∀ i : Fin n, ∀ u : ι, |a i u| ≤ M ∧ |b i u| ≤ M)
    (hlip : ∀ (i : Fin n) (u v : ι), |b i u - b i v| ≤ L * |a i u - a i v|) :
    (𝔼 ε : Fin n → ℤˣ, ⨆ u : ι, (h u + ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i u)) ≤
      𝔼 ε : Fin n → ℤˣ, ⨆ u : ι, (h u + L * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    obtain ⟨Mh, hMh⟩ := hh
    obtain ⟨M, hM⟩ := hbdd
    rw [expect_fin_units_succ, expect_fin_units_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    have hpt : ∀ ε' : Fin n → ℤˣ,
        (⨆ u : ι, (h u + ∑ i : Fin (n + 1),
            (((Fin.cons (1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * b i u)) +
          (⨆ v : ι, (h v + ∑ i : Fin (n + 1),
            (((Fin.cons (-1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * b i v)) ≤
        (⨆ u : ι, ((h u + L * a 0 u) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ u)) +
          (⨆ v : ι, ((h v - L * a 0 v) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ v)) := by
      intro ε'
      let c : ι → ℝ := fun u ↦ h u + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ u
      have h1 : ∀ u : ι,
          h u + ∑ i : Fin (n + 1),
            (((Fin.cons (1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * b i u =
          c u + b 0 u := fun u ↦ by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Units.val_one, Int.cast_one, one_mul, Fin.cons_succ, c]
        ring
      have h2 : ∀ v : ι,
          h v + ∑ i : Fin (n + 1),
            (((Fin.cons (-1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * b i v =
          c v - b 0 v := fun v ↦ by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Units.val_neg, Units.val_one, Int.cast_neg,
          Int.cast_one, neg_one_mul, Fin.cons_succ, c]
        ring
      simp_rw [h1, h2, show ∀ u, (h u + L * a 0 u) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ u =
        c u + L * a 0 u from fun u ↦ by dsimp only [c]; ring,
        show ∀ v, (h v - L * a 0 v) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ v =
        c v - L * a 0 v from fun v ↦ by dsimp only [c]; ring]
      have hc_bd : ∀ u : ι, |c u| ≤ Mh + (n : ℝ) * M := fun u ↦ by
        dsimp only [c]
        have hsum_abs : |∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ u| ≤
            ∑ i : Fin n, |((ε' i : ℤ) : ℝ) * b i.succ u| :=
          Finset.abs_sum_le_sum_abs _ _
        calc |h u + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ u|
            ≤ |h u| + ∑ i : Fin n, |((ε' i : ℤ) : ℝ) * b i.succ u| :=
              (abs_add_le _ _).trans (add_le_add_right hsum_abs |h u|)
          _ ≤ Mh + ∑ _i : Fin n, M := add_le_add (hMh u)
              (Finset.sum_le_sum fun i _ ↦ by
                rcases Int.units_eq_one_or (ε' i) with hs | hs <;> simp [hs, (hM i.succ u).2])
          _ = Mh + (n : ℝ) * M := by simp
      exact iSup_add_le_iSup_add_lipschitz hL c (a 0) (b 0) hc_bd
        (fun u ↦ (hM 0 u).1) (fun u ↦ (hM 0 u).2) (hlip 0)
    have havg1 := Finset.expect_le_expect (s := Finset.univ) fun ε' _ ↦ hpt ε'
    have hih_pos := ih (fun u ↦ h u + L * a 0 u)
      ⟨Mh + L * M, fun u ↦ by
        have hab := abs_add_le (h u) (L * a 0 u)
        have hmul : |L * a 0 u| ≤ L * M := by
          rw [abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left (hM 0 u).1 hL
        linarith [hMh u]⟩
      (fun i ↦ a i.succ) (fun i ↦ b i.succ) ⟨M, fun i u ↦ hM i.succ u⟩ (fun i u v ↦ hlip i.succ u v)
    have hih_neg := ih (fun v ↦ h v - L * a 0 v)
      ⟨Mh + L * M, fun v ↦ by
        have hab := abs_sub (h v) (L * a 0 v)
        have hmul : |L * a 0 v| ≤ L * M := by
          rw [abs_mul, abs_of_nonneg hL]; exact mul_le_mul_of_nonneg_left (hM 0 v).1 hL
        linarith [hMh v]⟩
      (fun i ↦ a i.succ) (fun i ↦ b i.succ) ⟨M, fun i u ↦ hM i.succ u⟩ (fun i u v ↦ hlip i.succ u v)
    have heq_pos : ∀ ε' : Fin n → ℤˣ,
        (⨆ u : ι, ((h u + L * a 0 u) + L * ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * a i.succ u)) =
        (⨆ u : ι, (h u + L * ∑ i : Fin (n + 1),
          (((Fin.cons (1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * a i u)) :=
      fun ε' ↦ by congr 1; ext u; rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]; ring
    have heq_neg : ∀ ε' : Fin n → ℤˣ,
        (⨆ v : ι, ((h v - L * a 0 v) + L * ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * a i.succ v)) =
        (⨆ v : ι, (h v + L * ∑ i : Fin (n + 1),
          (((Fin.cons (-1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * a i v)) :=
      fun ε' ↦ by congr 1; ext v; rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]; ring
    simp_rw [heq_pos, heq_neg] at hih_pos hih_neg
    have hsplit_mid :
        (𝔼 ε' : Fin n → ℤˣ,
          ((⨆ u : ι, ((h u + L * a 0 u) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ u)) +
            (⨆ v : ι, ((h v - L * a 0 v) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ v)))) =
        (𝔼 ε' : Fin n → ℤˣ,
          ⨆ u : ι, ((h u + L * a 0 u) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ u)) +
        (𝔼 ε' : Fin n → ℤˣ,
          ⨆ v : ι, ((h v - L * a 0 v) + ∑ i : Fin n, ((ε' i : ℤ) : ℝ) * b i.succ v)) :=
      Finset.expect_add_distrib _ _ _
    have hsplit_rhs :
        (𝔼 ε' : Fin n → ℤˣ,
          ((⨆ u : ι, (h u + L * ∑ i : Fin (n + 1),
              (((Fin.cons (1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * a i u)) +
            (⨆ v : ι, (h v + L * ∑ i : Fin (n + 1),
              (((Fin.cons (-1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * a i v)))) =
        (𝔼 ε' : Fin n → ℤˣ,
          ⨆ u : ι, (h u + L * ∑ i : Fin (n + 1),
            (((Fin.cons (1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * a i u)) +
        (𝔼 ε' : Fin n → ℤˣ,
          ⨆ v : ι, (h v + L * ∑ i : Fin (n + 1),
            (((Fin.cons (-1 : ℤˣ) ε' : Fin (n + 1) → ℤˣ) i : ℤ) : ℝ) * a i v)) :=
      Finset.expect_add_distrib _ _ _
    linarith

/-- **Talagrand's Rademacher contraction lemma**: for any nonempty index type $\iota$, $L \ge 0$,
and uniformly bounded families $a, b : \mathrm{Fin}\, n \to \iota \to \mathbb{R}$ satisfying
$|b_i(u) - b_i(v)| \le L |a_i(u) - a_i(v)|$, the empirical Rademacher supremum of $b$ is bounded
by $L$ times that of $a$. -/
theorem talagrand_rademacher_contraction {ι : Type*} [Nonempty ι] {n : ℕ}
    {L : ℝ} (hL : 0 ≤ L) (a b : Fin n → ι → ℝ)
    (hbdd : ∃ M : ℝ, ∀ i : Fin n, ∀ u : ι, |a i u| ≤ M ∧ |b i u| ≤ M)
    (hlip : ∀ (i : Fin n) (u v : ι), |b i u - b i v| ≤ L * |a i u - a i v|) :
    (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ u : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i u) ≤
      L * (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ u : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨u₀⟩ := ‹Nonempty ι›
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hn⟩ u₀).1
    have hdrift := expect_iSup_rademacher_contraction_drift hL (fun _ : ι ↦ (0 : ℝ))
      ⟨0, fun _ ↦ by simp⟩ a b ⟨M, hM⟩ hlip
    simp only [zero_add] at hdrift
    have hpull : ∀ ε : Fin n → ℤˣ,
        (⨆ u : ι, L * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u) =
          L * ⨆ u : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u := by
      intro ε
      rcases eq_or_lt_of_le hL with rfl | hL_pos
      · simp
      · have hb : BddAbove (Set.range fun u : ι ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u) :=
          ⟨(n : ℝ) * M, by
            rintro _ ⟨u, rfl⟩
            calc ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u
                ≤ ∑ i : Fin n, |((ε i : ℤ) : ℝ) * a i u| :=
                  (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
              _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ ↦ by
                  rcases Int.units_eq_one_or (ε i) with hs | hs <;> simp [hs, (hM i u).1]
              _ = (n : ℝ) * M := by simp⟩
        have hbL : BddAbove (Set.range fun v : ι ↦ L * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i v) :=
          ⟨L * (⨆ u : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u), by
            rintro _ ⟨v, rfl⟩
            exact mul_le_mul_of_nonneg_left (le_ciSup hb v) hL_pos.le⟩
        refine le_antisymm
          (ciSup_le fun u ↦ mul_le_mul_of_nonneg_left (le_ciSup hb u) hL_pos.le) ?_
        rw [← le_div_iff₀' hL_pos]
        refine ciSup_le fun u ↦ ?_
        rw [le_div_iff₀' hL_pos]
        exact le_ciSup hbL u
    simp_rw [hpull] at hdrift
    rw [← Finset.mul_expect] at hdrift
    simp_rw [← Finset.mul_expect]
    calc (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, ⨆ u : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i u
        ≤ (n : ℝ)⁻¹ * (L * 𝔼 ε : Fin n → ℤˣ, ⨆ u : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u) :=
          mul_le_mul_of_nonneg_left hdrift (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = L * ((n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, ⨆ u : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i u) := by
          ring

/-- Pointwise envelope `|clsScalarOutput σ w W_c W_v W_qk x_cls X| ≤ Bw * BWc * L_σ * BWv * Bx`
for bounded single-head `[CLS]` Transformer parameters and `rowL1LInfNorm X ≤ Bx`. -/
lemma abs_clsScalarOutput_le {T d k : ℕ} (hT : 0 < T) {σ : ℝ → ℝ}
    {w : Fin d → ℝ} {W_c : Matrix (Fin k) (Fin d) ℝ}
    {W_v : Matrix (Fin d) (Fin k) ℝ} {W_qk : Matrix (Fin d) (Fin d) ℝ}
    {x_cls : Fin d → ℝ} {X : Matrix (Fin T) (Fin d) ℝ}
    {Bw BWc BWv L_σ Bx : ℝ}
    (hw : vecL1Norm w ≤ Bw) (hWc : rowL1LInfNorm W_cᵀ ≤ BWc)
    (hWv : rowL1LInfNorm W_vᵀ ≤ BWv) (hX : rowL1LInfNorm X ≤ Bx)
    (hL : 0 ≤ L_σ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0) :
    |clsScalarOutput σ w W_c W_v W_qk x_cls X| ≤ Bw * BWc * L_σ * BWv * Bx := by
  have hBx : 0 ≤ Bx := (rowL1LInfNorm_nonneg X).trans hX
  have hBWv : 0 ≤ BWv := (rowL1LInfNorm_nonneg W_vᵀ).trans hWv
  have hBWc : 0 ≤ BWc := (rowL1LInfNorm_nonneg W_cᵀ).trans hWc
  have hΔ : 0 ≤ L_σ * BWv * Bx := by positivity
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  let p : Fin T → ℝ := Finset.univ.softmax (X *ᵥ (W_qkᵀ *ᵥ x_cls))
  have hp_nn : ∀ t : Fin T, 0 ≤ p t := fun t ↦ Finset.softmax_nonneg _ _ t
  have hu : ∀ j : Fin d, |(Xᵀ *ᵥ p) j| ≤ Bx := fun j ↦ by
    have hrow : ∀ t : Fin T, |X t j| ≤ Bx := fun t ↦
      (abs_entry_le_rowL1LInfNorm X t j).trans hX
    calc |(Xᵀ *ᵥ p) j| = |∑ t : Fin T, X t j * p t| := rfl
      _ ≤ ∑ t : Fin T, |X t j| * p t :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ by
            rw [abs_mul, abs_of_nonneg (hp_nn t)])
      _ ≤ ∑ t : Fin T, Bx * p t :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hrow t) (hp_nn t)
      _ = Bx * ∑ t : Fin T, p t := (Finset.mul_sum _ _ _).symm
      _ = Bx := by rw [Finset.sum_softmax hne _, mul_one]
  let q : Fin k → ℝ := fun r ↦ σ ((W_vᵀ *ᵥ (Xᵀ *ᵥ p)) r)
  have hq : ∀ r : Fin k, |q r| ≤ L_σ * BWv * Bx := fun r ↦ by
    have hinner := (abs_mulVec_sub_le_rowL1LInfNorm W_vᵀ hBx (u' := 0)
      (fun j ↦ by simpa only [Pi.zero_apply, sub_zero] using hu j) r).trans
      (mul_le_mul_of_nonneg_right hWv hBx)
    simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at hinner
    dsimp only [q]
    rw [← sub_zero (σ _), ← hσ0]
    exact (hσ _ 0).trans (by
      rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left hinner hL).trans_eq (by ring))
  have hy : ∀ j : Fin d, |clsRepresentation σ W_c W_v W_qk x_cls X j| ≤
      BWc * (L_σ * BWv * Bx) := fun j ↦ by
    rw [clsRepresentation_def]
    have h1 := (abs_mulVec_sub_le_rowL1LInfNorm W_cᵀ hΔ (u := q) (u' := 0)
      (fun r ↦ by simpa only [Pi.zero_apply, sub_zero] using hq r) j).trans
      (mul_le_mul_of_nonneg_right hWc hΔ)
    simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at h1
    exact h1
  rw [clsScalarOutput_def, dotProduct]
  calc |∑ j : Fin d, w j * clsRepresentation σ W_c W_v W_qk x_cls X j|
      ≤ ∑ j : Fin d, |w j| * |clsRepresentation σ W_c W_v W_qk x_cls X j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin d, |w j| * (BWc * (L_σ * BWv * Bx)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
    _ = vecL1Norm w * (BWc * (L_σ * BWv * Bx)) := by rw [vecL1Norm_def, Finset.sum_mul]
    _ ≤ Bw * (BWc * (L_σ * BWv * Bx)) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg hBWc hΔ)
    _ = Bw * BWc * L_σ * BWv * Bx := by ring

private lemma paperEmpiricalRademacher_nonneg_of_symm {α : Type*} {n : ℕ} (x : Fin n → α)
    {𝒮 : Set (α → ℝ)} (hsym : ∀ f ∈ 𝒮, -f ∈ 𝒮)
    {M : ℝ} (hbdd : ∀ f ∈ 𝒮, ∀ i : Fin n, |f (x i)| ≤ M) :
    0 ≤ paperEmpiricalRademacher 𝒮 x := by
  rcases 𝒮.eq_empty_or_nonempty with rfl | h𝒮_ne
  · rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_empty]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_of_isEmpty]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
        expect_fin_units_classical]
      refine Finset.expect_nonneg fun ε _ ↦ ?_
      simp_rw [Fintype.card_fin]
      obtain ⟨f₀, hf₀⟩ := h𝒮_ne
      have hb : BddAbove ((fun f : α → ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)) '' 𝒮) :=
        ⟨M, by
          rintro _ ⟨f, hf, rfl⟩; dsimp only
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * f (x i)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
            _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ by
                  rcases Int.units_eq_one_or (ε i) with hs | hs <;> simp [hs, hbdd f hf i])
                (inv_nonneg.mpr hn_pos.le)
            _ = M := by simp [hn_pos.ne']⟩
      have h1 := le_csSup hb (mem_image_of_mem _ hf₀)
      have h2 := le_csSup hb (mem_image_of_mem _ (hsym f₀ hf₀))
      have hneg : ((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (-f₀) (x i)) =
          -((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f₀ (x i)) := by
        simp [Finset.sum_neg_distrib]
      linarith

/-- **Single-head `[CLS]` Transformer Rademacher contraction inequality**: the empirical Rademacher
complexity of `singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls` is bounded by
$2 B_w B_{W_c} L_\sigma B_{W_v}$ times the empirical Rademacher complexity of the signed softmax
feature class $\mathcal{S}$. -/
theorem cls_transformer_rademacher_le_signed_feature {T d k n : ℕ}
    {Bw BWc BWv L_σ : ℝ} (hBw : 0 ≤ Bw) (hBWc : 0 ≤ BWc) (hBWv : 0 ≤ BWv) (hL : 0 ≤ L_σ)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ))
    (x_cls : Fin d → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) :
    paperEmpiricalRademacher (singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls) X ≤
      2 * Bw * BWc * L_σ * BWv *
        paperEmpiricalRademacher
          {f : Matrix (Fin T) (Fin d) ℝ → ℝ |
            ∃ (s : ℝ) (j : Fin d) (W_qk : Matrix (Fin d) (Fin d) ℝ),
              (s = 1 ∨ s = -1) ∧ W_qk ∈ 𝒲_qk ∧
              f = fun M ↦ s * (Mᵀ *ᵥ Finset.univ.softmax (M *ᵥ (W_qkᵀ *ᵥ x_cls))) j} X := by
  let ℱ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
  let 𝒮 : Set (Matrix (Fin T) (Fin d) ℝ → ℝ) :=
    {f | ∃ (s : ℝ) (j : Fin d) (W_qk : Matrix (Fin d) (Fin d) ℝ),
      (s = 1 ∨ s = -1) ∧ W_qk ∈ 𝒲_qk ∧
      f = fun M ↦ s * (Mᵀ *ᵥ Finset.univ.softmax (M *ᵥ (W_qkᵀ *ᵥ x_cls))) j}
  let Bx_max : ℝ := ∑ i : Fin n, rowL1LInfNorm (X i)
  have hBx_nn : 0 ≤ Bx_max := Finset.sum_nonneg fun i _ ↦ rowL1LInfNorm_nonneg (X i)
  have hBx_max : ∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx_max := fun i ↦
    Finset.single_le_sum (fun j _ ↦ rowL1LInfNorm_nonneg (X j)) (Finset.mem_univ i)
  have h𝒮_sym : ∀ f ∈ 𝒮, -f ∈ 𝒮 := by
    rintro _ ⟨s, j, W_qk, hs, hW, rfl⟩
    refine ⟨-s, j, W_qk, ?_, hW, by ext M; simp⟩
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by norm_num)
  have hu_bd : ∀ (W_qk : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (j : Fin d),
      |((X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))) j| ≤ Bx_max := by
    intro W_qk i j
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [Matrix.mulVec, dotProduct, hBx_nn]
    · have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      let p : Fin T → ℝ := Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))
      have hp_nn : ∀ t : Fin T, 0 ≤ p t := fun t ↦ Finset.softmax_nonneg _ _ t
      have hrow_i : ∀ t : Fin T, |(X i) t j| ≤ Bx_max := fun t ↦
        (abs_entry_le_rowL1LInfNorm (X i) t j).trans (hBx_max i)
      calc |((X i)ᵀ *ᵥ p) j|
          = |∑ t : Fin T, (X i) t j * p t| := rfl
        _ ≤ ∑ t : Fin T, |(X i) t j| * p t :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ by
              rw [abs_mul, abs_of_nonneg (hp_nn t)])
        _ ≤ ∑ t : Fin T, Bx_max * p t :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hrow_i t) (hp_nn t)
        _ = Bx_max * ∑ t : Fin T, p t := (Finset.mul_sum _ _ _).symm
        _ = Bx_max := by rw [Finset.sum_softmax hne _, mul_one]
  have h𝒮_bd : ∀ f ∈ 𝒮, ∀ i : Fin n, |f (X i)| ≤ Bx_max := by
    rintro _ ⟨s, j, W_qk, hs, _, rfl⟩ i; rcases hs with rfl | rfl <;> simpa using hu_bd W_qk i j
  have h𝒮_rad_nn : 0 ≤ paperEmpiricalRademacher 𝒮 X :=
    paperEmpiricalRademacher_nonneg_of_symm X h𝒮_sym h𝒮_bd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [paperEmpiricalRademacher_def, paperEmpiricalRademacher_def,
      ProbabilityTheory.empiricalRademacherComplexity_of_isEmpty,
      ProbabilityTheory.empiricalRademacherComplexity_of_isEmpty, mul_zero]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hℱ_sub : ℱ ⊆ {0} := by
      rintro f hf; dsimp only [ℱ] at hf; rw [singleHeadTransformerClass_def] at hf
      obtain ⟨w, W_c, W_v, W_qk, _, _, _, _, rfl⟩ := hf
      ext M; simp [clsScalarOutput_def, dotProduct]
    exact ((paperEmpiricalRademacher_def ℱ X).le.trans
      ((ProbabilityTheory.empiricalRademacherComplexity_mono hℱ_sub
        ⟨0, fun _ h i ↦ by rw [Set.mem_singleton_iff.mp h]; simp⟩).trans_eq
        (ProbabilityTheory.empiricalRademacherComplexity_singleton 0 X))).trans
      (mul_nonneg (by positivity) h𝒮_rad_nn)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hℱ_sub : ℱ ⊆ {0} := by
      rintro f hf; dsimp only [ℱ] at hf; rw [singleHeadTransformerClass_def] at hf
      obtain ⟨w, W_c, W_v, W_qk, _, _, _, _, rfl⟩ := hf
      ext M; simp [clsScalarOutput_def, clsRepresentation_def, Matrix.mulVec, dotProduct]
    exact ((paperEmpiricalRademacher_def ℱ X).le.trans
      ((ProbabilityTheory.empiricalRademacherComplexity_mono hℱ_sub
        ⟨0, fun _ h i ↦ by rw [Set.mem_singleton_iff.mp h]; simp⟩).trans_eq
        (ProbabilityTheory.empiricalRademacherComplexity_singleton 0 X))).trans
      (mul_nonneg (by positivity) h𝒮_rad_nn)
  rcases 𝒲_qk.eq_empty_or_nonempty with rfl | h𝒲_ne
  · have hℱ_emp : ℱ = ∅ := by ext f; dsimp only [ℱ]; simp [singleHeadTransformerClass_def]
    change paperEmpiricalRademacher ℱ X ≤ _
    rw [hℱ_emp, paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_empty]
    exact mul_nonneg (by positivity) h𝒮_rad_nn
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let WvSet := {W_v : Matrix (Fin d) (Fin k) ℝ // rowL1LInfNorm W_vᵀ ≤ BWv}
    let WqkSet := {W_qk : Matrix (Fin d) (Fin d) ℝ // W_qk ∈ 𝒲_qk}
    let ι := WvSet × Fin k × WqkSet
    let wv0 : WvSet := ⟨0, by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWv⟩
    let r0 : Fin k := ⟨0, hk⟩
    obtain ⟨W_qk0, hW_qk0⟩ := h𝒲_ne
    have hι_ne : Nonempty ι := ⟨(wv0, r0, ⟨W_qk0, hW_qk0⟩)⟩
    let u : Matrix (Fin d) (Fin d) ℝ → Fin n → Fin d → ℝ :=
      fun W_qk i ↦ (X i)ᵀ *ᵥ Finset.univ.softmax ((X i) *ᵥ (W_qkᵀ *ᵥ x_cls))
    let a : Fin n → ι → ℝ := fun i θ ↦ (θ.1.1ᵀ *ᵥ u θ.2.2.1 i) θ.2.1
    let b : Fin n → ι → ℝ := fun i θ ↦ σ (a i θ)
    have ha_bd : ∀ (i : Fin n) (θ : ι), |a i θ| ≤ BWv * Bx_max := fun i θ ↦ by
      have h1 := abs_mulVec_sub_le_rowL1LInfNorm θ.1.1ᵀ hBx_nn (u := u θ.2.2.1 i) (u' := 0)
        (fun j ↦ by simpa only [Pi.zero_apply, sub_zero] using hu_bd θ.2.2.1 i j) θ.2.1
      simpa only [a, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] using
        h1.trans (mul_le_mul_of_nonneg_right θ.1.2 hBx_nn)
    have hb_bd : ∀ (i : Fin n) (θ : ι), |b i θ| ≤ L_σ * (BWv * Bx_max) := fun i θ ↦ by
      dsimp only [b]; rw [← sub_zero (σ (a i θ)), ← hσ0]
      exact (hσ (a i θ) 0).trans (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left (ha_bd i θ) hL)
    let M_ab : ℝ := max (BWv * Bx_max) (L_σ * (BWv * Bx_max))
    have hbdd_ab : ∃ M : ℝ, ∀ i : Fin n, ∀ θ : ι, |a i θ| ≤ M ∧ |b i θ| ≤ M :=
      ⟨M_ab, fun i θ ↦ ⟨(ha_bd i θ).trans (le_max_left _ _), (hb_bd i θ).trans (le_max_right _ _)⟩⟩
    have hbdd_b_sum : ∀ ε : Fin n → ℤˣ,
        BddAbove (Set.range fun θ : ι ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ) := fun ε ↦
      ⟨(n : ℝ) * M_ab, by
        rintro _ ⟨θ, rfl⟩
        calc ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ
            ≤ ∑ i : Fin n, |((ε i : ℤ) : ℝ) * b i θ| :=
              (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin n, M_ab := Finset.sum_le_sum fun i _ ↦ by
              have hbi : |((ε i : ℤ) : ℝ) * b i θ| ≤ M_ab := by
                rcases Int.units_eq_one_or (ε i) with hs | hs <;>
                  simp only [hs, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
                    one_mul, neg_mul, abs_neg] <;>
                  exact (hb_bd i θ).trans (le_max_right _ _)
              exact hbi
          _ = (n : ℝ) * M_ab := by simp⟩
    have hstep1 : ∀ ε : Fin n → ℤˣ,
        sSup ((fun f : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (X i)) '' ℱ) ≤
        Bw * BWc * ((n : ℝ)⁻¹ * ((⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ) +
          (⨆ θ : ι, ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * b i θ))) := by
      intro ε
      have h0_le : ∀ δ : Fin n → ℤˣ, 0 ≤ ⨆ θ : ι, ∑ i : Fin n, ((δ i : ℤ) : ℝ) * b i θ := fun δ ↦
        (show (∑ i : Fin n, ((δ i : ℤ) : ℝ) * b i (wv0, r0, ⟨W_qk0, hW_qk0⟩)) = 0 by
          simp [b, a, wv0, hσ0]).symm.trans_le
          (le_ciSup (hbdd_b_sum δ) (wv0, r0, ⟨W_qk0, hW_qk0⟩))
      have hℱ_ne : ℱ.Nonempty := ⟨clsScalarOutput σ 0 0 0 W_qk0 x_cls, by
        dsimp only [ℱ]; rw [singleHeadTransformerClass_def]
        exact ⟨0, 0, 0, W_qk0, by rw [vecL1Norm_def]; simp [hBw],
          by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWc,
          by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWv,
          hW_qk0, rfl⟩⟩
      refine csSup_le (hℱ_ne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩; dsimp only
      dsimp only [ℱ] at hf; rw [singleHeadTransformerClass_def] at hf
      obtain ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, hWqk, rfl⟩ := hf
      let α : Fin k → ℝ := fun r ↦ ∑ j : Fin d, w j * W_c r j
      have hα_sum : ∑ r : Fin k, |α r| ≤ Bw * BWc := by
        calc ∑ r : Fin k, |α r|
            ≤ ∑ r : Fin k, ∑ j : Fin d, |w j * W_c r j| :=
              Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |w j| * ∑ r : Fin k, |W_cᵀ j r| := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
                rw [abs_mul, Matrix.transpose_apply]
          _ ≤ ∑ j : Fin d, |w j| * BWc := Finset.sum_le_sum fun j _ ↦ by
              exact mul_le_mul_of_nonneg_left
                ((row_sum_abs_le_rowL1LInfNorm W_cᵀ j).trans hWc) (abs_nonneg _)
          _ = vecL1Norm w * BWc := by rw [vecL1Norm_def, Finset.sum_mul]
          _ ≤ Bw * BWc := mul_le_mul_of_nonneg_right hw hBWc
      let θ_of : Fin k → ι := fun r ↦ (⟨W_v, hWv⟩, r, ⟨W_qk, hWqk⟩)
      have hsum_eq : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * clsScalarOutput σ w W_c W_v W_qk x_cls (X i) =
          ∑ r : Fin k, α r * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i (θ_of r) := by
        have hcls_eq : ∀ i : Fin n, clsScalarOutput σ w W_c W_v W_qk x_cls (X i) =
            ∑ r : Fin k, α r * b i (θ_of r) := fun i ↦ by
          rw [clsScalarOutput_def, clsRepresentation_def, dotProduct]
          simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          dsimp only [α, b, a, θ_of, u]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; ring
        simp_rw [hcls_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      let B_sup : ℝ := (⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ) +
        (⨆ θ : ι, ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * b i θ)
      have habs_r : ∀ r : Fin k, |∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i (θ_of r)| ≤ B_sup := fun r ↦
        abs_le'.mpr
          ⟨(le_ciSup (hbdd_b_sum ε) (θ_of r)).trans (le_add_of_nonneg_right (h0_le (-ε))),
           by
             have hneg_sum : -(∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i (θ_of r)) =
                 ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * b i (θ_of r) := by simp [Finset.sum_neg_distrib]
             rw [hneg_sum]
             exact (le_ciSup (hbdd_b_sum (-ε)) (θ_of r)).trans (le_add_of_nonneg_left (h0_le ε))⟩
      have hinner : ∑ i : Fin n, ((ε i : ℤ) : ℝ) * clsScalarOutput σ w W_c W_v W_qk x_cls (X i) ≤
          Bw * BWc * B_sup := by
        rw [hsum_eq]
        calc ∑ r : Fin k, α r * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i (θ_of r)
            ≤ ∑ r : Fin k, |α r| * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i (θ_of r)| :=
              ((le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)).trans_eq
                (Finset.sum_congr rfl fun r _ ↦ abs_mul _ _)
          _ ≤ ∑ r : Fin k, |α r| * B_sup :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (habs_r r) (abs_nonneg _)
          _ = (∑ r : Fin k, |α r|) * B_sup := (Finset.sum_mul _ _ _).symm
          _ ≤ (Bw * BWc) * B_sup :=
              mul_le_mul_of_nonneg_right hα_sum (add_nonneg (h0_le ε) (h0_le (-ε)))
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * clsScalarOutput σ w W_c W_v W_qk x_cls (X i)
          ≤ (n : ℝ)⁻¹ * (Bw * BWc * B_sup) :=
            mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hn_pos.le)
        _ = Bw * BWc * ((n : ℝ)⁻¹ * B_sup) := by ring
    have hexp1 : paperEmpiricalRademacher ℱ X ≤ 2 * Bw * BWc *
        (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ) := by
      rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
        expect_fin_units_classical]; simp_rw [Fintype.card_fin]
      have havg := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hstep1 ε
      have hneg_exp : (𝔼 ε : Fin n → ℤˣ,
          (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * b i θ) =
          𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ :=
        Fintype.expect_equiv (Equiv.neg (Fin n → ℤˣ)) _ _ fun _ ↦ rfl
      have hlin : (𝔼 ε : Fin n → ℤˣ,
          Bw * BWc * ((n : ℝ)⁻¹ * ((⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ) +
            (⨆ θ : ι, ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * b i θ)))) =
          Bw * BWc *
            ((𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ) +
            (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, (((-ε) i : ℤ) : ℝ) * b i θ)) := by
        simp_rw [mul_add, Finset.expect_add_distrib, ← Finset.mul_expect]
      rw [hlin, hneg_exp] at havg; linarith
    have hstep2 := talagrand_rademacher_contraction hL a b hbdd_ab (fun i θ₁ θ₂ ↦ hσ _ _)
    have hstep3 : ∀ ε : Fin n → ℤˣ,
        ((n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i θ) ≤
          BWv * sSup ((fun g : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
            (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (X i)) '' 𝒮) := by
      intro ε
      have h𝒮_ne : 𝒮.Nonempty := ⟨_, ⟨1, ⟨0, hd⟩, W_qk0, Or.inl rfl, hW_qk0, rfl⟩⟩
      have hb_𝒮 : BddAbove ((fun g : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (X i)) '' 𝒮) :=
        ⟨Bx_max, by
          rintro _ ⟨g, hg, rfl⟩; dsimp only
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (X i)|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * g (X i)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
            _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, Bx_max := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ by
                  rcases Int.units_eq_one_or (ε i) with hs | hs <;> simp [hs, h𝒮_bd g hg i])
                (inv_nonneg.mpr hn_pos.le)
            _ = Bx_max := by simp [hn_pos.ne']⟩
      let M_ε : ℝ := sSup ((fun g : Matrix (Fin T) (Fin d) ℝ → ℝ ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (X i)) '' 𝒮)
      have habs_j : ∀ (W_qk : Matrix (Fin d) (Fin d) ℝ) (hWqk : W_qk ∈ 𝒲_qk) (j : Fin d),
          |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u W_qk i j| ≤ M_ε := fun W_qk hWqk j ↦ by
        let g_pos : Matrix (Fin T) (Fin d) ℝ → ℝ :=
          fun M ↦ (1 : ℝ) * (Mᵀ *ᵥ Finset.univ.softmax (M *ᵥ (W_qkᵀ *ᵥ x_cls))) j
        let g_neg : Matrix (Fin T) (Fin d) ℝ → ℝ :=
          fun M ↦ (-1 : ℝ) * (Mᵀ *ᵥ Finset.univ.softmax (M *ᵥ (W_qkᵀ *ᵥ x_cls))) j
        refine abs_le'.mpr
          ⟨by simpa [g_pos, u] using
            le_csSup hb_𝒮 (mem_image_of_mem _ ⟨1, j, W_qk, Or.inl rfl, hWqk, rfl⟩),
           by
             have hneg_eq : -((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u W_qk i j) =
                 (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g_neg (X i) := by
               simp [g_neg, u, Finset.sum_neg_distrib]
             rw [hneg_eq]
             exact le_csSup hb_𝒮 (mem_image_of_mem _ ⟨-1, j, W_qk, Or.inr rfl, hWqk, rfl⟩)⟩
      have hMε_nn : 0 ≤ M_ε := (abs_nonneg _).trans (habs_j W_qk0 hW_qk0 ⟨0, hd⟩)
      have hsup_le : (⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i θ) ≤
          (n : ℝ) * (BWv * M_ε) := by
        refine ciSup_le fun θ ↦ (inv_mul_le_iff₀ hn_pos).mp ?_
        have hrew : (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i θ =
            (θ.1.1ᵀ *ᵥ fun j : Fin d ↦
              (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u θ.2.2.1 i j) θ.2.1 := by
          dsimp only [a]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hrew]
        have h1 := abs_mulVec_sub_le_rowL1LInfNorm θ.1.1ᵀ hMε_nn
          (u := fun j : Fin d ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * u θ.2.2.1 i j)
          (u' := 0)
          (fun j ↦ by simpa only [Pi.zero_apply, sub_zero] using habs_j θ.2.2.1 θ.2.2.2 j)
          θ.2.1
        have h2 := h1.trans (mul_le_mul_of_nonneg_right θ.1.2 hMε_nn)
        simp only [Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at h2
        exact (le_abs_self _).trans h2
      calc (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i θ
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (BWv * M_ε)) :=
            mul_le_mul_of_nonneg_left hsup_le (inv_nonneg.mpr hn_pos.le)
        _ = BWv * M_ε := inv_mul_cancel_left₀ hn_pos.ne' _
    have hexp3 : (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i θ) ≤
        BWv * paperEmpiricalRademacher 𝒮 X := by
      rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
        expect_fin_units_classical]; simp_rw [Fintype.card_fin]
      exact (Finset.expect_le_expect fun ε _ ↦ hstep3 ε).trans_eq (Finset.mul_expect _ _ _).symm
    calc paperEmpiricalRademacher ℱ X
        ≤ 2 * Bw * BWc *
            (𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * b i θ) := hexp1
      _ ≤ 2 * Bw * BWc *
            (L_σ * 𝔼 ε : Fin n → ℤˣ, (n : ℝ)⁻¹ * ⨆ θ : ι, ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a i θ) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ ≤ 2 * Bw * BWc * (L_σ * (BWv * paperEmpiricalRademacher 𝒮 X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp3 hL) (by positivity)
      _ = 2 * Bw * BWc * L_σ * BWv * paperEmpiricalRademacher 𝒮 X := by ring

end TalagrandContraction

end Papers.arxiv_2410_11500
