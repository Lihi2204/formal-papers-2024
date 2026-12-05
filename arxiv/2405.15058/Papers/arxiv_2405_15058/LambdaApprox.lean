module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Remoteness of graphs with given size and connectivity constraints",
   arXiv:2405.15058, https://arxiv.org/abs/2405.15058, DOI:
   https://doi.org/10.1016/j.disc.2025.114451. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15058.LambdaPathComplete

/-!
# Linear Approximation of `ρ(PK^λ_{n, m})` and the `λ = 4` Obstruction

Formalizes Proposition 4.5(a)–(b), the Proposition 4.5(b) strict-lower-bound boundary counterexample
at `(n, m) = (8, 16)`, and the closing Section 4 remark on `λ = 4` from Dankelmann, Mafunda, and
Mallu (`arXiv:2405.15058v1`), under standard Lean axioms.

## Main declarations

- **Proposition 4.5(a)**: `exists_eps_remoteness_pkLambda_two`.
- **Proposition 4.5(b) (repaired and exact-size strict forms)**:
  `exists_eps_remoteness_pkLambda_three`, `exists_eps_remoteness_pkLambda_three_strict`.
- **Proposition 4.5(b) boundary counterexample at `(n, m) = (8, 16)`**: `mobiusChordGraph`,
  `instDecidableRelMobiusChordGraphAdj`, `mobiusChordGraph_adj_iff`,
  `card_edgeFinset_mobiusChordGraph`, `isEdgeConnected_mobiusChordGraph`,
  `erratum_prop_4_5_b_counterexample`.
- **Closing remark on `λ = 4`**: `lambdaFourK2Blocks`, `lambdaFourK2Blocks_def`,
  `remoteness_g1Blocks_four`, `remoteness_lambdaFourK2Blocks`,
  `lambda_four_g1_not_max_remoteness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.15058v1`):
- Proposition 4.5(a) and `\label{eq:bound-on-epsilon-for-lambda=2}` (lines 786–792, 801–844):
  `exists_eps_remoteness_pkLambda_two`.
- Proposition 4.5(b) (lines 793–798, 846): `exists_eps_remoteness_pkLambda_three`,
  `exists_eps_remoteness_pkLambda_three_strict`, `erratum_prop_4_5_b_counterexample`.
- Closing remark for `λ = 4` (lines 867–876): `lambdaFourK2Blocks`, `remoteness_g1Blocks_four`,
  `remoteness_lambdaFourK2Blocks`, `lambda_four_g1_not_max_remoteness`.

## Formalization Notes

In Proposition 4.5(b) (`main.tex`, lines 793–798,
`arXiv:2405.15058v1`), the strict lower bound `1 < ε` does not hold at `(n, m) = (8, 16)`:
`(9 / 4) * 8 - eps3 8 = 15 ≤ 16 < 28` (and `mobiusChordGraph` is an explicit `3`-edge-connected
graph on `Fin 8` of exact size `16`), while `pkLambda 3 8 16` has size `18` and remoteness `13 / 7`,
so `13 / 7 = 8 / 4 - 16 / (2 * 7) + ε` forces `ε = 1` (`erratum_prop_4_5_b_counterexample`). The
sharp bound over all `(n, m)` in the stated range is `1 ≤ ε < 3 / 2`
(`exists_eps_remoteness_pkLambda_three`), while strict `1 < ε < 3 / 2` holds whenever
`m = (pkLambda 3 n m).edgeFinset.card` (`exists_eps_remoteness_pkLambda_three_strict`).
-/

public section

namespace Papers.arxiv_2405_15058

open SimpleGraph

/-! ### 1. Shared Arithmetic Helpers and Proposition 4.5(a) (`λ = 2`) -/

private lemma two_mul_choose_two_real (s : ℕ) :
    2 * ((s.choose 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [choose_two_add s 1, show (1 : ℕ).choose 2 = 0 by decide]; push_cast; linarith

private lemma le_add_one_mul_sq (lam k : ℕ) : k ≤ (lam + 1) * k ^ 2 := by
  have hk : k ≤ k ^ 2 := by rw [sq]; cases k with | zero => simp | succ m => nlinarith
  exact hk.trans (Nat.le_mul_of_pos_left _ (by omega))

private lemma four_le_of_bounds_two {n m : ℕ}
    (hmin : (5 : ℝ) / 3 * (n : ℝ) - eps2 n ≤ (m : ℝ)) (hmax : m < n.choose 2) :
    4 ≤ n ∧ m ≤ n.choose 2 - 1 := by
  have hn4 : 4 ≤ n := by
    by_contra! hlt; interval_cases n
    · simp at hmax
    · simp at hmax
    · have hm0 : m = 0 := by rw [show (2 : ℕ).choose 2 = 1 by decide] at hmax; omega
      rw [hm0, eps2_def] at hmin; norm_num at hmin
    · have hm2 : m ≤ 2 := by rw [show (3 : ℕ).choose 2 = 3 by decide] at hmax; omega
      rw [eps2_def] at hmin; norm_num at hmin; omega
  exact ⟨hn4, by omega⟩

/-- Proposition 4.5(a): for `(5 / 3) * n - eps2 n ≤ m < n.choose 2`, the remoteness of
`pkLambda 2 n m` equals `n / 3 - 2 * m / (3 * (n - 1)) + ε` for some `ε ∈ (2 / 3, 5 / 3)`. -/
theorem exists_eps_remoteness_pkLambda_two {n m : ℕ}
    (hmin : (5 : ℝ) / 3 * (n : ℝ) - eps2 n ≤ (m : ℝ)) (hmax : m < n.choose 2) :
    ∃ ε : ℝ, 2 / 3 < ε ∧ ε < 5 / 3 ∧
      (pkLambda 2 n m).remoteness =
        (n : ℝ) / 3 - 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)) + ε := by
  obtain ⟨hn, hm_ub⟩ := four_le_of_bounds_two hmin hmax
  obtain ⟨hpc, _, _, hm_le, _, hgap_fn, _⟩ :=
    pkLambda_spec.{0, 0} (lam := 2) (n := n) (m := m) (by simp) hn hm_ub
  have hgap : (pkLambda 2 n m).edgeFinset.card ≤ m + 1 := by
    simpa using hgap_fn (by simpa using hmin)
  set G := pkLambda 2 n m; set mstar := G.edgeFinset.card; set d := mstar - m
  have hmstar : m + d = mstar := by omega
  have hd : d ≤ 1 := by omega
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let ε : ℝ := G.remoteness - ((n : ℝ) / 3 - 2 * (m : ℝ) / (3 * ((n : ℝ) - 1)))
  have hbounds : 2 * ((n : ℝ) - 1) < 3 * ((n : ℝ) - 1) * ε ∧
      3 * ((n : ℝ) - 1) * ε < 5 * ((n : ℝ) - 1) := by
    rw [isLambdaPathComplete_def] at hpc
    rcases hpc with ⟨k, a, b, hk, ha, hb, hab, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ | ⟨h23, _⟩
    · have hn_eq : 3 * k + a + b = n := by
        have hc := Fintype.card_congr e.toEquiv
        rw [Fintype.card_fin, card_g1Blocks_verts] at hc; omega
      have hm_eq : mstar = 5 * k - 2 + (a + b).choose 2 + 2 * a := by
        let _ : DecidableRel (cliqueListSeqSum (g1Blocks 2 k a b)).Adj := Classical.decRel _
        have he := e.card_edgeFinset_eq.trans (card_edgeFinset_g1Blocks 2 k a b hk)
        rw [show (2 : ℕ).choose 2 = 1 by decide] at he; dsimp [mstar]; omega
      have hrem : G.remoteness =
          ((3 * k ^ 2 - k + 2 * k * (a + b) + b : ℕ) : ℝ) / ((n : ℝ) - 1) := by
        rw [e.remoteness_eq, remoteness_def, card_g1Blocks_verts, hn_eq,
          maxTransmission_g1Blocks (by simp) hk ha hb hab]
      have hk2 : k ≤ 3 * k ^ 2 := le_add_one_mul_sq 2 k
      have hnR_eq : (n : ℝ) = 3 * (k : ℝ) + (a : ℝ) + (b : ℝ) := by exact_mod_cast hn_eq.symm
      have hmR : (m : ℝ) = (10 * (k : ℝ) - 4 + ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) - 1) +
            4 * (a : ℝ) - 2 * (d : ℝ)) / 2 := by
        have h1 : (m : ℝ) + (d : ℝ) = (mstar : ℝ) := by exact_mod_cast hmstar
        have h2 : (mstar : ℝ) = 5 * (k : ℝ) - 2 + (((a + b).choose 2 : ℕ) : ℝ) + 2 * (a : ℝ) := by
          rw [hm_eq]; push_cast [show 2 ≤ 5 * k by omega]; ring
        have hch := two_mul_choose_two_real (a + b); push_cast at hch; linarith
      have htrR : ((3 * k ^ 2 - k + 2 * k * (a + b) + b : ℕ) : ℝ) =
          3 * (k : ℝ) ^ 2 - (k : ℝ) + 2 * (k : ℝ) * ((a : ℝ) + (b : ℝ)) + (b : ℝ) := by
        push_cast [hk2]; ring
      have hε_eq : 3 * ((n : ℝ) - 1) * ε =
          4 * ((n : ℝ) - 1) - (2 * (k : ℝ) + (b : ℝ) + 2 * (d : ℝ)) := by
        dsimp only [ε]; rw [hrem]; field_simp [hn1_pos.ne']; rw [htrR, hmR, hnR_eq]; ring
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hdR0 : (0 : ℝ) ≤ d := by exact_mod_cast Nat.zero_le d
      have hdR1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      rw [hε_eq]; exact ⟨by linarith, by linarith⟩
    · have hn_eq : 3 * k + 1 + a + b = n := by
        have hc := Fintype.card_congr e.toEquiv
        rw [Fintype.card_fin, card_g2Blocks_verts] at hc; omega
      have hm_eq : mstar = 5 * k + (a + b).choose 2 + a := by
        let _ : DecidableRel (cliqueListSeqSum (g2Blocks 2 k a b)).Adj := Classical.decRel _
        have he := e.card_edgeFinset_eq.trans (card_edgeFinset_g2Blocks 2 k a b)
        rw [show (2 : ℕ).choose 2 = 1 by decide] at he; dsimp [mstar]; omega
      have hrem : G.remoteness =
          ((3 * k ^ 2 + k + (2 * k + 1) * (a + b) + b : ℕ) : ℝ) / ((n : ℝ) - 1) := by
        rw [e.remoteness_eq, remoteness_def, card_g2Blocks_verts, hn_eq,
          maxTransmission_g2Blocks (by simp) ha hb]
      have hnR_eq : (n : ℝ) = 3 * (k : ℝ) + 1 + (a : ℝ) + (b : ℝ) := by exact_mod_cast hn_eq.symm
      have hmR : (m : ℝ) = (10 * (k : ℝ) + ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) - 1) +
            2 * (a : ℝ) - 2 * (d : ℝ)) / 2 := by
        have h1 : (m : ℝ) + (d : ℝ) = (mstar : ℝ) := by exact_mod_cast hmstar
        have h2 : (mstar : ℝ) = 5 * (k : ℝ) + (((a + b).choose 2 : ℕ) : ℝ) + (a : ℝ) := by
          rw [hm_eq]; push_cast; ring
        have hch := two_mul_choose_two_real (a + b); push_cast at hch; linarith
      have hε_eq : 3 * ((n : ℝ) - 1) * ε =
          3 * ((n : ℝ) - 1) + (k : ℝ) + (b : ℝ) - 2 * (d : ℝ) := by
        dsimp only [ε]; rw [hrem]; field_simp [hn1_pos.ne']; push_cast; rw [hmR, hnR_eq]; ring
      have hkR : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
      have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hdR0 : (0 : ℝ) ≤ d := by exact_mod_cast Nat.zero_le d
      have hdR1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      rw [hε_eq]; exact ⟨by linarith, by linarith⟩
    · omega
  refine ⟨ε, ?_, ?_, by dsimp [ε]; ring⟩
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith [hbounds.1]
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith [hbounds.2]

/-! ### 2. Proposition 4.5(b) (`λ = 3`): Sharp Repaired and Exact-Size Bounds -/

private lemma five_le_of_bounds_three {n m : ℕ}
    (hmin : (9 : ℝ) / 4 * (n : ℝ) - eps3 n ≤ (m : ℝ)) (hmax : m < n.choose 2) :
    5 ≤ n ∧ m ≤ n.choose 2 - 1 := by
  have hn5 : 5 ≤ n := by
    by_contra! hlt; interval_cases n
    · simp at hmax
    · simp at hmax
    · have hm0 : m = 0 := by rw [show (2 : ℕ).choose 2 = 1 by decide] at hmax; omega
      rw [hm0, eps3_def] at hmin; norm_num at hmin
    · have hm2 : m ≤ 2 := by rw [show (3 : ℕ).choose 2 = 3 by decide] at hmax; omega
      rw [eps3_def] at hmin; norm_num at hmin; omega
    · have hm5 : m ≤ 5 := by rw [show (4 : ℕ).choose 2 = 6 by decide] at hmax; omega
      rw [eps3_def] at hmin; norm_num at hmin; omega
  exact ⟨hn5, by omega⟩

private lemma eps_three_core {n m : ℕ}
    (hmin : (9 : ℝ) / 4 * (n : ℝ) - eps3 n ≤ (m : ℝ)) (hmax : m < n.choose 2) :
    let ε : ℝ := (pkLambda 3 n m).remoteness -
      ((n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)))
    1 ≤ ε ∧ (m = (pkLambda 3 n m).edgeFinset.card → 1 < ε) ∧ ε < 3 / 2 ∧
      (pkLambda 3 n m).remoteness =
        (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + ε := by
  intro ε
  obtain ⟨hn, hm_ub⟩ := five_le_of_bounds_three hmin hmax
  obtain ⟨hpc, _, _, hm_le, hmin_pk, hgap_fn, _⟩ :=
    pkLambda_spec.{0, 0} (lam := 3) (n := n) (m := m) (by simp) hn hm_ub
  have hgap : (pkLambda 3 n m).edgeFinset.card ≤ m + 2 := by
    simpa using hgap_fn (by simpa using hmin)
  set G := pkLambda 3 n m; set mstar := G.edgeFinset.card; set d := mstar - m
  have hmstar : m + d = mstar := by omega
  have hd : d ≤ 2 := by omega
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hε_def : ε = G.remoteness - ((n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1))) := rfl
  have hd0_of_prev : ∀ (L : List ℕ), IsLambdaPathComplete 3 (cliqueListSeqSum L) →
      Fintype.card (Σ i : Fin L.length, Fin L[i]) = n →
      (∀ [DecidableRel (cliqueListSeqSum L).Adj],
        (cliqueListSeqSum L).edgeFinset.card + 1 = mstar) → d = 0 := by
    intro L hpcL hcardL hedgeL; by_contra hd0
    let _ : DecidableRel (cliqueListSeqSum L).Adj := Classical.decRel _
    have he := hedgeL
    have hle := (hmin_pk (cliqueListSeqSum L) hcardL hpcL (by omega)).1; omega
  have hmain : 0 ≤ 2 * ((n : ℝ) - 1) * (ε - 1) ∧
      (d = 0 → 0 < 2 * ((n : ℝ) - 1) * (ε - 1)) ∧
      2 * ((n : ℝ) - 1) * (ε - 1) < (n : ℝ) - 1 := by
    rw [isLambdaPathComplete_def] at hpc
    rcases hpc with ⟨k, a, b, hk, ha, hb, hab, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ |
        ⟨_, k, a, hk, ha, ⟨e⟩⟩
    · have hn_eq : 4 * k + a + b = n := by
        have hc := Fintype.card_congr e.toEquiv
        rw [Fintype.card_fin, card_g1Blocks_verts] at hc; omega
      have hm_eq : mstar = 9 * k - 3 + (a + b).choose 2 + 3 * a := by
        let _ : DecidableRel (cliqueListSeqSum (g1Blocks 3 k a b)).Adj := Classical.decRel _
        have he := e.card_edgeFinset_eq.trans (card_edgeFinset_g1Blocks 3 k a b hk)
        rw [show (3 : ℕ).choose 2 = 3 by decide] at he; dsimp [mstar]; omega
      have hrem : G.remoteness =
          ((4 * k ^ 2 - k + 2 * k * (a + b) + b : ℕ) : ℝ) / ((n : ℝ) - 1) := by
        rw [e.remoteness_eq, remoteness_def, card_g1Blocks_verts, hn_eq,
          maxTransmission_g1Blocks (by simp) hk ha hb hab]
      have hnR_eq : (n : ℝ) = 4 * (k : ℝ) + (a : ℝ) + (b : ℝ) := by exact_mod_cast hn_eq.symm
      have hmR : (m : ℝ) = (18 * (k : ℝ) - 6 + ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) - 1) +
            6 * (a : ℝ) - 2 * (d : ℝ)) / 2 := by
        have h1 : (m : ℝ) + (d : ℝ) = (mstar : ℝ) := by exact_mod_cast hmstar
        have h2 : (mstar : ℝ) = 9 * (k : ℝ) - 3 + (((a + b).choose 2 : ℕ) : ℝ) + 3 * (a : ℝ) := by
          rw [hm_eq]; push_cast [show 3 ≤ 9 * k by omega]; ring
        have hch := two_mul_choose_two_real (a + b); push_cast at hch; linarith
      have htrR : ((4 * k ^ 2 - k + 2 * k * (a + b) + b : ℕ) : ℝ) =
          4 * (k : ℝ) ^ 2 - (k : ℝ) + 2 * (k : ℝ) * ((a : ℝ) + (b : ℝ)) + (b : ℝ) := by
        push_cast [le_add_one_mul_sq 3 k]; ring
      have hε_eq : 2 * ((n : ℝ) - 1) * (ε - 1) = (k : ℝ) + (a : ℝ) - 1 - (d : ℝ) := by
        rw [hε_def, hrem]; field_simp [hn1_pos.ne']; rw [htrR, hmR, hnR_eq]; ring
      have hge0 : (d : ℝ) ≤ (k : ℝ) + (a : ℝ) - 1 := by
        rcases eq_or_lt_of_le ha with rfl | ha2
        · have hb3 : 3 ≤ b := by omega
          have hd_zero : d = 0 := by
            rcases eq_or_lt_of_le hb3 with rfl | hb4
            · have heps : eps3 n = 3 := by simp [eps3_def, show n % 4 = 0 by omega]
              have hmstar_val : mstar = 9 * k + 6 := by
                rw [hm_eq, show (1 + 3 : ℕ).choose 2 = 6 by decide]; omega
              have hm_ge : 9 * k + 6 ≤ m := by
                have hmin' : (9 * k + 6 : ℝ) ≤ (m : ℝ) := by
                  rw [heps, hnR_eq] at hmin; push_cast at hmin; linarith
                exact_mod_cast hmin'
              omega
            · refine hd0_of_prev (g2Blocks 3 k (b - 1) 1)
                ((isLambdaPathComplete_def 3 _).mpr
                  (Or.inr (Or.inl ⟨k, b - 1, 1, by omega, le_rfl, ⟨Iso.refl⟩⟩)))
                (by rw [card_g2Blocks_verts]; omega) (fun {_} ↦ ?_)
              rw [card_edgeFinset_g2Blocks, show (3 : ℕ).choose 2 = 3 by decide,
                show b - 1 + 1 = b by omega, hm_eq, add_comm 1 b, choose_two_add b 1,
                show (1 : ℕ).choose 2 = 0 by decide]; omega
          rw [hd_zero]; have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
          push_cast; linarith
        · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha2
          have hdR : (d : ℝ) ≤ 2 := by exact_mod_cast hd
          linarith
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hdR0 : (0 : ℝ) ≤ d := by exact_mod_cast Nat.zero_le d
      rw [hε_eq]; exact ⟨by linarith, fun hd0 ↦ by rw [hd0]; push_cast; linarith, by linarith⟩
    · have hn_eq : 4 * k + 1 + a + b = n := by
        have hc := Fintype.card_congr e.toEquiv
        rw [Fintype.card_fin, card_g2Blocks_verts] at hc; omega
      have hm_eq : mstar = 9 * k + (a + b).choose 2 + a := by
        let _ : DecidableRel (cliqueListSeqSum (g2Blocks 3 k a b)).Adj := Classical.decRel _
        have he := e.card_edgeFinset_eq.trans (card_edgeFinset_g2Blocks 3 k a b)
        rw [show (3 : ℕ).choose 2 = 3 by decide] at he; dsimp [mstar]; omega
      have hrem : G.remoteness =
          ((4 * k ^ 2 + k + (2 * k + 1) * (a + b) + b : ℕ) : ℝ) / ((n : ℝ) - 1) := by
        rw [e.remoteness_eq, remoteness_def, card_g2Blocks_verts, hn_eq,
          maxTransmission_g2Blocks (by simp) ha hb]
      have hnR_eq : (n : ℝ) = 4 * (k : ℝ) + 1 + (a : ℝ) + (b : ℝ) := by exact_mod_cast hn_eq.symm
      have hmR : (m : ℝ) = (18 * (k : ℝ) + ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ) - 1) +
            2 * (a : ℝ) - 2 * (d : ℝ)) / 2 := by
        have h1 : (m : ℝ) + (d : ℝ) = (mstar : ℝ) := by exact_mod_cast hmstar
        have h2 : (mstar : ℝ) = 9 * (k : ℝ) + (((a + b).choose 2 : ℕ) : ℝ) + (a : ℝ) := by
          rw [hm_eq]; push_cast; ring
        have hch := two_mul_choose_two_real (a + b); push_cast at hch; linarith
      have hε_eq : 2 * ((n : ℝ) - 1) * (ε - 1) = (k : ℝ) + (b : ℝ) - (d : ℝ) := by
        rw [hε_def, hrem]; field_simp [hn1_pos.ne']; push_cast; rw [hmR, hnR_eq]; ring
      have hge0 : (d : ℝ) ≤ (k : ℝ) + (b : ℝ) := by
        by_cases hkb : 2 ≤ k + b
        · have hkbR : (2 : ℝ) ≤ (k : ℝ) + (b : ℝ) := by exact_mod_cast hkb
          have hdR : (d : ℝ) ≤ 2 := by exact_mod_cast hd
          linarith
        · obtain ⟨rfl, rfl⟩ : k = 0 ∧ b = 1 := by omega
          have hd_zero : d = 0 := by
            rcases eq_or_lt_of_le ha with rfl | ha4
            · have hmstar_val : mstar = 9 := by rw [hm_eq, show (3 + 1 : ℕ).choose 2 = 6 by decide]
              have hmin' := hmin
              rw [show n = 5 by omega, eps3_def] at hmin'; norm_num at hmin'; omega
            · refine hd0_of_prev (g2Blocks 3 0 (a - 1) 2)
                ((isLambdaPathComplete_def 3 _).mpr
                  (Or.inr (Or.inl ⟨0, a - 1, 2, by omega, by omega, ⟨Iso.refl⟩⟩)))
                (by rw [card_g2Blocks_verts]; omega) (fun {_} ↦ ?_)
              rw [card_edgeFinset_g2Blocks, show a - 1 + 2 = a + 1 by omega, hm_eq]; omega
          simp [hd_zero]
      have hkR : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
      have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
      have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hdR0 : (0 : ℝ) ≤ d := by exact_mod_cast Nat.zero_le d
      rw [hε_eq]; exact ⟨by linarith, fun hd0 ↦ by rw [hd0]; push_cast; linarith, by linarith⟩
    · have hn_eq : 4 * k + 3 + a = n := by
        have hc := Fintype.card_congr e.toEquiv
        rw [Fintype.card_fin, card_g3Blocks_verts] at hc; omega
      have hm_eq : mstar = 9 * k + 4 + 3 * a + a.choose 2 := by
        let _ : DecidableRel (cliqueListSeqSum (g3Blocks k a)).Adj := Classical.decRel _
        exact e.card_edgeFinset_eq.trans (card_edgeFinset_g3Blocks k a hk)
      have hrem : G.remoteness =
          ((4 * k ^ 2 + 5 * k + (2 * k + 1) * a + 2 : ℕ) : ℝ) / ((n : ℝ) - 1) := by
        rw [e.remoteness_eq, remoteness_def, card_g3Blocks_verts, hn_eq,
          maxTransmission_g3Blocks hk ha]
      have hnR_eq : (n : ℝ) = 4 * (k : ℝ) + 3 + (a : ℝ) := by exact_mod_cast hn_eq.symm
      have hmR : (m : ℝ) =
          (18 * (k : ℝ) + 8 + 6 * (a : ℝ) + (a : ℝ) * ((a : ℝ) - 1) - 2 * (d : ℝ)) / 2 := by
        have h1 : (m : ℝ) + (d : ℝ) = (mstar : ℝ) := by exact_mod_cast hmstar
        have h2 : (mstar : ℝ) = 9 * (k : ℝ) + 4 + 3 * (a : ℝ) + ((a.choose 2 : ℕ) : ℝ) := by
          rw [hm_eq]; push_cast; ring
        linarith [two_mul_choose_two_real a]
      have hε_eq : 2 * ((n : ℝ) - 1) * (ε - 1) = (k : ℝ) + 1 - (d : ℝ) := by
        rw [hε_def, hrem]; field_simp [hn1_pos.ne']; push_cast; rw [hmR, hnR_eq]; ring
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
      have hdR0 : (0 : ℝ) ≤ d := by exact_mod_cast Nat.zero_le d
      have hdR2 : (d : ℝ) ≤ 2 := by exact_mod_cast hd
      rw [hε_eq]; exact ⟨by linarith, fun hd0 ↦ by rw [hd0]; push_cast; linarith, by linarith⟩
  exact ⟨by nlinarith [hmain.1], fun _ ↦ by nlinarith [hmain.2.1 (by omega)],
    by nlinarith [hmain.2.2], by rw [hε_def]; ring⟩

/-- Proposition 4.5(b) (repaired): for `(9 / 4) * n - eps3 n ≤ m < n.choose 2`, the remoteness of
`pkLambda 3 n m` equals `n / 4 - m / (2 * (n - 1)) + ε` for some `ε` satisfying `1 ≤ ε < 3 / 2`. -/
theorem exists_eps_remoteness_pkLambda_three {n m : ℕ}
    (hmin : (9 : ℝ) / 4 * (n : ℝ) - eps3 n ≤ (m : ℝ)) (hmax : m < n.choose 2) :
    ∃ ε : ℝ, 1 ≤ ε ∧ ε < 3 / 2 ∧
      (pkLambda 3 n m).remoteness =
        (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + ε := by
  have h := eps_three_core hmin hmax; exact ⟨_, h.1, h.2.2.1, h.2.2.2⟩

/-- Proposition 4.5(b) with strict lower bound `1 < ε` whenever `m` equals the exact edge count of
`pkLambda 3 n m`. -/
theorem exists_eps_remoteness_pkLambda_three_strict {n m : ℕ}
    (hmin : (9 : ℝ) / 4 * (n : ℝ) - eps3 n ≤ (m : ℝ)) (hmax : m < n.choose 2)
    (hm : m = (pkLambda 3 n m).edgeFinset.card) :
    ∃ ε : ℝ, 1 < ε ∧ ε < 3 / 2 ∧
      (pkLambda 3 n m).remoteness =
        (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + ε := by
  have h := eps_three_core hmin hmax; exact ⟨_, h.2.1 hm, h.2.2.1, h.2.2.2⟩

/-! ### 3. Common-Neighbor Edge-Connectivity Engine and Erratum 3 (`(n, m) = (8, 16)`) -/

private lemma isEdgeReachable_of_commonNeighbors {V : Type*} {G : SimpleGraph V} {lam : ℕ}
    {u v : V} (hadj : G.Adj u v) (S : Finset V)
    (hS : ∀ z ∈ S, G.Adj u z ∧ G.Adj v z) (hcard : lam ≤ S.card + 1) :
    G.IsEdgeReachable lam u v := by
  intro F hF; by_cases huv : s(u, v) ∈ F
  · by_cases hex : ∃ z ∈ S, s(u, z) ∉ F ∧ s(v, z) ∉ F
    · obtain ⟨z, hz, huz, hvz⟩ := hex; obtain ⟨h1, h2⟩ := hS z hz
      exact (Adj.reachable (deleteEdges_adj.mpr ⟨h1, huz⟩)).trans
        (Adj.reachable (deleteEdges_adj.mpr ⟨h2.symm, by rwa [Sym2.eq_swap]⟩))
    · exfalso
      have hex_e : ∀ z : S, ∃ e : Sym2 V, e ∈ F ∧ (e = s(u, z.1) ∨ e = s(v, z.1)) := fun z ↦ by
        by_cases h1 : s(u, z.1) ∈ F
        · exact ⟨s(u, z.1), h1, Or.inl rfl⟩
        · exact ⟨s(v, z.1), by by_contra h2; exact hex ⟨z.1, z.2, h1, h2⟩, Or.inr rfl⟩
      let φ : Option S → Sym2 V | none => s(u, v) | some z => Classical.choose (hex_e z)
      have hφ_mem : ∀ x : Option S, φ x ∈ F
        | none => huv | some z => (Classical.choose_spec (hex_e z)).1
      have hne_uv : ∀ z : S, φ (some z) ≠ s(u, v) := fun z heq ↦ by
        dsimp only [φ] at heq; obtain ⟨hu_z, hv_z⟩ := hS z.1 z.2
        rcases (Classical.choose_spec (hex_e z)).2 with h | h <;> rw [h, Sym2.eq_iff] at heq
        · rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> [exact hv_z.ne rfl; exact hadj.ne rfl]
        · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hadj.ne rfl; exact hu_z.ne rfl]
      have hφ_inj : Function.Injective φ := by
        rintro (_ | z₁) (_ | z₂) heq
        · rfl
        · exact absurd heq.symm (hne_uv z₂)
        · exact absurd heq (hne_uv z₁)
        · congr 1; apply Subtype.ext; dsimp only [φ] at heq
          obtain ⟨hu1, _⟩ := hS z₁.1 z₁.2; obtain ⟨hu2, hv2⟩ := hS z₂.1 z₂.2
          rcases (Classical.choose_spec (hex_e z₁)).2 with h1 | h1 <;>
            rcases (Classical.choose_spec (hex_e z₂)).2 with h2 | h2 <;>
            rw [h1, h2, Sym2.eq_iff] at heq
          · rcases heq with ⟨_, h⟩ | ⟨rfl, _⟩ <;> [exact h; exact absurd rfl hu2.ne]
          · rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact absurd rfl hadj.ne;
              exact absurd rfl hu2.ne]
          · rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact absurd rfl hadj.symm.ne;
              exact absurd rfl hu1.ne]
          · rcases heq with ⟨_, h⟩ | ⟨rfl, _⟩ <;> [exact h; exact absurd rfl hv2.ne]
      have hle : (Set.range φ).encard ≤ F.encard :=
        Set.encard_le_encard (by rintro _ ⟨x, rfl⟩; exact hφ_mem x)
      rw [hφ_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_option,
        Fintype.card_coe] at hle
      have hlt : S.card + 1 < lam := Nat.cast_lt.mp (hle.trans_lt hF); omega
  · exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj, huv⟩)

/-- The square `C_8^2` of the `8`-cycle on `Fin 8`, in which distinct vertices are adjacent iff
their cyclic step mod `8` has length `1` or `2`. This graph is `4`-regular and `3`-edge-connected
of order `8` and exact size `16`. -/
def mobiusChordGraph : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ ((j - i).val ≤ 2 ∨ 6 ≤ (j - i).val)
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `mobiusChordGraph`. -/
instance instDecidableRelMobiusChordGraphAdj : DecidableRel mobiusChordGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ ((j - i).val ≤ 2 ∨ 6 ≤ (j - i).val)))

/-- Adjacency characterization for `mobiusChordGraph`. -/
@[simp]
theorem mobiusChordGraph_adj_iff (i j : Fin 8) :
    mobiusChordGraph.Adj i j ↔ i ≠ j ∧ ((j - i).val ≤ 2 ∨ 6 ≤ (j - i).val) := Iff.rfl

/-- `mobiusChordGraph` has exact size `16`. -/
theorem card_edgeFinset_mobiusChordGraph : mobiusChordGraph.edgeFinset.card = 16 := by decide

/-- `mobiusChordGraph` is `3`-edge-connected. -/
theorem isEdgeConnected_mobiusChordGraph : mobiusChordGraph.IsEdgeConnected 3 := by
  have hstep : ∀ i : Fin 8, mobiusChordGraph.IsEdgeReachable 3 i (i + 1) := fun i ↦
    isEdgeReachable_of_commonNeighbors (by fin_cases i <;> decide) ({i - 1, i + 2} : Finset (Fin 8))
      (fun z hz ↦ by fin_cases i <;> fin_cases z <;> revert hz <;> decide)
      (by fin_cases i <;> decide)
  have h0 : ∀ (d : ℕ) (hd : d < 8), mobiusChordGraph.IsEdgeReachable 3 ⟨0, by decide⟩ ⟨d, hd⟩ := by
    intro d; induction d with
    | zero => intro _; exact .rfl
    | succ d ih =>
      intro hd
      have h1 : (⟨d, by omega⟩ : Fin 8) + 1 = ⟨d + 1, hd⟩ := by
        apply Fin.ext; rw [Fin.val_add]; change (d + 1) % 8 = d + 1; omega
      exact (ih (by omega)).trans (h1 ▸ hstep ⟨d, by omega⟩)
  exact fun u v ↦ (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)

/-- Boundary counterexample to strict `1 < ε` in Proposition 4.5(b) (`arXiv:2405.15058v1`) at
`(n, m) = (8, 16)`: all hypotheses hold, `mobiusChordGraph` realizes a `3`-edge-connected graph on
`Fin 8` of exact size `16`, and `pkLambda 3 8 16` has size `18` and remoteness `13 / 7`, forcing
`ε = 1`. -/
theorem erratum_prop_4_5_b_counterexample :
    (9 : ℝ) / 4 * (8 : ℝ) - eps3 8 ≤ (16 : ℝ) ∧
    16 < (8 : ℕ).choose 2 ∧
    mobiusChordGraph.IsEdgeConnected 3 ∧
    mobiusChordGraph.edgeFinset.card = 16 ∧
    (pkLambda 3 8 16).edgeFinset.card = 18 ∧
    (pkLambda 3 8 16).remoteness = 13 / 7 ∧
    ¬ ∃ ε : ℝ, 1 < ε ∧ ε < 3 / 2 ∧
      (pkLambda 3 8 16).remoteness =
        (8 : ℝ) / 4 - (16 : ℝ) / (2 * ((8 : ℝ) - 1)) + ε := by
  have hmin : (9 : ℝ) / 4 * (8 : ℝ) - eps3 8 ≤ (16 : ℝ) := by rw [eps3_def]; norm_num
  have hmax : 16 < (8 : ℕ).choose 2 := by decide
  obtain ⟨hpc_pk, _, _, hm_le, _, hgap_fn, huniq⟩ :=
    pkLambda_spec.{0, 0} (lam := 3) (n := 8) (m := 16) (by simp) (by decide) (by decide)
  have hgap : (pkLambda 3 8 16).edgeFinset.card ≤ 18 := by
    simpa using hgap_fn (by simpa using hmin)
  have hno_16_17 : ∀ (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj],
      IsLambdaPathComplete 3 H → H.edgeFinset.card ≠ 16 ∧ H.edgeFinset.card ≠ 17 := by
    intro H _ hH; rw [isLambdaPathComplete_def] at hH
    rcases hH with ⟨k, a, b, hk, ha, hb, hab, ⟨e⟩⟩ | ⟨k, a, b, ha, hb, ⟨e⟩⟩ | ⟨_, k, a, hk, ha, ⟨e⟩⟩
    · have hn_eq : 4 * k + a + b = 8 := by
        have hc := Fintype.card_congr e.toEquiv; rw [Fintype.card_fin, card_g1Blocks_verts] at hc
        omega
      have hab4 : 4 ≤ a + b := by
        rcases eq_or_lt_of_le ha with rfl | _
        · omega
        · rcases eq_or_lt_of_le (show 2 ≤ a by omega) with rfl | _ <;> omega
      obtain rfl : k = 1 := by omega
      let _ : DecidableRel (cliqueListSeqSum (g1Blocks 3 1 a b)).Adj := Classical.decRel _
      have hmH := e.card_edgeFinset_eq.trans (card_edgeFinset_g1Blocks 3 1 a b le_rfl)
      rw [show a + b = 4 by omega, show (3 : ℕ).choose 2 = 3 by decide,
        show (4 : ℕ).choose 2 = 6 by decide] at hmH; omega
    · have hn_eq : 4 * k + 1 + a + b = 8 := by
        have hc := Fintype.card_congr e.toEquiv; rw [Fintype.card_fin, card_g2Blocks_verts] at hc
        omega
      obtain rfl : k = 0 := by omega
      let _ : DecidableRel (cliqueListSeqSum (g2Blocks 3 0 a b)).Adj := Classical.decRel _
      have hmH := e.card_edgeFinset_eq.trans (card_edgeFinset_g2Blocks 3 0 a b)
      rw [show a + b = 7 by omega, show (7 : ℕ).choose 2 = 21 by decide] at hmH; omega
    · have hc := Fintype.card_congr e.toEquiv
      rw [Fintype.card_fin, card_g3Blocks_verts] at hc; omega
  have h18_card : (pkLambda 3 8 16).edgeFinset.card = 18 := by
    have ⟨h16, h17⟩ := hno_16_17 (pkLambda 3 8 16) hpc_pk; omega
  let H18 := cliqueListSeqSum (g1Blocks 3 1 2 2)
  let _ : DecidableRel H18.Adj := Classical.decRel _
  have hH18_pc : IsLambdaPathComplete 3 H18 := (isLambdaPathComplete_def 3 H18).mpr
    (Or.inl ⟨1, 2, 2, le_rfl, by decide, by decide, by decide, ⟨Iso.refl⟩⟩)
  have hH18_verts : Fintype.card (Σ i : Fin (g1Blocks 3 1 2 2).length, Fin (g1Blocks 3 1 2 2)[i]) =
      8 := by rw [card_g1Blocks_verts]
  have hH18_edges : H18.edgeFinset.card = 18 := by rw [card_edgeFinset_g1Blocks 3 1 2 2 le_rfl]; rfl
  obtain ⟨e_iso⟩ := huniq H18 hH18_verts hH18_pc (hH18_edges.trans h18_card.symm)
  have hrem_pk : (pkLambda 3 8 16).remoteness = 13 / 7 := by
    rw [← e_iso.remoteness_eq, remoteness_def, hH18_verts,
      maxTransmission_g1Blocks (by simp) le_rfl (by decide) (by decide) (by decide)]; norm_num
  refine ⟨hmin, hmax, isEdgeConnected_mobiusChordGraph, card_edgeFinset_mobiusChordGraph,
    h18_card, hrem_pk, ?_⟩
  rintro ⟨ε, hε1, _, hε_eq⟩; rw [hrem_pk] at hε_eq; linarith

/-! ### 4. Closing Remark on `λ = 4`: General `λ`-Edge-Connectivity and `H₁` vs. `H₂` -/

private lemma getElem_congr_list {L₁ L₂ : List ℕ} (h : L₁ = L₂) (idx : ℕ)
    (hidx : idx < L₁.length) : L₁[idx] = L₂[idx]'(h ▸ hidx) := by subst h; rfl

private lemma isEdgeConnected_cliqueListSeqSum_of_deg {L : List ℕ} {lam : ℕ}
    (hlen : 2 ≤ L.length) (hpos : ∀ i : Fin L.length, 0 < L[i])
    (hmul : ∀ r : Fin (L.length - 1), lam ≤ L[r.val] * L[r.val + 1])
    (hdeg0 : 2 ≤ L[0]'(by omega) → lam + 1 ≤ L[0]'(by omega) + L[1]'(by omega))
    (hdegEnd : 2 ≤ L[L.length - 1]'(by omega) →
      lam + 1 ≤ L[L.length - 2]'(by omega) + L[L.length - 1]'(by omega))
    (hdegInt : ∀ i : Fin L.length, (hi0 : 0 < i.val) → (hik : i.val + 1 < L.length) →
      2 ≤ L[i] → lam + 1 ≤ L[i.val - 1]'(by omega) + L[i.val] + L[i.val + 1]'hik) :
    (cliqueListSeqSum L).IsEdgeConnected lam := by
  classical
  let V := Σ k_idx : Fin L.length, Fin L[k_idx]
  have hsame : ∀ (i : Fin L.length) (x y : Fin L[i]),
      (cliqueListSeqSum L).IsEdgeReachable lam ⟨i, x⟩ ⟨i, y⟩ := by
    intro i x y; by_cases hxy : x = y
    · subst hxy; exact .rfl
    · have h2 : 2 ≤ L[i] := by have := x.isLt; have := y.isLt; omega
      have hadj : (cliqueListSeqSum L).Adj ⟨i, x⟩ ⟨i, y⟩ := by
        rw [cliqueListSeqSum_def, cliqueSeqSum_adj_iff]
        exact ⟨fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2), Or.inl rfl⟩
      let B : Finset (Fin L.length) := Finset.univ.filter fun j : Fin L.length ↦
        j = i ∨ j.val + 1 = i.val ∨ i.val + 1 = j.val
      let emb : ∀ j : Fin L.length, Fin L[j] ↪ V :=
        fun j ↦ ⟨fun w ↦ ⟨j, w⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
      let T : Finset V := B.biUnion fun j ↦ Finset.univ.map (emb j)
      let S : Finset V := (T.erase ⟨i, x⟩).erase ⟨i, y⟩
      have hS_adj : ∀ z ∈ S, (cliqueListSeqSum L).Adj ⟨i, x⟩ z ∧
          (cliqueListSeqSum L).Adj ⟨i, y⟩ z := by
        intro z hz
        have hzy : z ≠ ⟨i, y⟩ := (Finset.mem_erase.mp hz).1
        have hzx : z ≠ ⟨i, x⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        obtain ⟨j, hjB, hz_map⟩ :=
          Finset.mem_biUnion.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz_map
        have hblk : i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
          rcases (Finset.mem_filter.mp hjB).2 with rfl | h | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        rw [cliqueListSeqSum_def, cliqueSeqSum_adj_iff, cliqueSeqSum_adj_iff]
        exact ⟨⟨hzx.symm, hblk⟩, ⟨hzy.symm, hblk⟩⟩
      have hT_card : T.card = ∑ j ∈ B, L[j] := by
        rw [Finset.card_biUnion]; · exact Finset.sum_congr rfl fun j _ ↦ by simp
        intro j₁ _ j₂ _ hne; change Disjoint (Finset.univ.map (emb j₁)) (Finset.univ.map (emb j₂))
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz1; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hz2
        exact hne (congrArg Sigma.fst heq).symm
      have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      have hxT : (⟨i, x⟩ : V) ∈ T :=
        Finset.mem_biUnion.mpr ⟨i, hiB, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      have hyT : (⟨i, y⟩ : V) ∈ T.erase ⟨i, x⟩ := Finset.mem_erase.mpr
        ⟨fun h ↦ hxy (eq_of_heq (Sigma.mk.inj h).2).symm,
          Finset.mem_biUnion.mpr ⟨i, hiB, Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩⟩
      have hS_card : S.card + 2 = T.card := by
        have := Finset.card_erase_add_one hyT; have := Finset.card_erase_add_one hxT
        dsimp only [S]; omega
      have hpair_le : ∀ (a b : Fin L.length), a.val < b.val → a ∈ B → b ∈ B →
          L[a] + L[b] ≤ ∑ j ∈ B, L[j] := fun a b hab haB hbB ↦ by
        have hsub : ({a, b} : Finset (Fin L.length)) ⊆ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin L.length ↦ L[j]) hsub
        rwa [Finset.sum_pair (Fin.ne_of_val_ne (by omega))] at hle
      have hT_ge : lam + 1 ≤ T.card := by
        rw [hT_card]
        by_cases hi0 : i.val = 0
        · have hle := hpair_le ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Fin.ext hi0.symm)⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (by dsimp; omega))⟩)
          exact (hdeg0 (by simpa [Fin.getElem_fin, hi0] using h2)).trans hle
        · by_cases hik : i.val + 1 < L.length
          · let jm : Fin L.length := ⟨i.val - 1, by omega⟩
            let jp : Fin L.length := ⟨i.val + 1, hik⟩
            have hjm : jm ∈ B :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by dsimp [jm]; omega))⟩
            have hjp : jp ∈ B :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr rfl)⟩
            have hsub : ({jm, i, jp} : Finset (Fin L.length)) ⊆ B := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin L.length ↦ L[j]) hsub
            rw [Finset.sum_insert (by simp [Fin.ext_iff, jm, jp]; omega),
              Finset.sum_pair (Fin.ne_of_val_ne (by dsimp [jp]; omega))] at hle
            exact (hdegInt i (Nat.pos_of_ne_zero hi0) hik h2).trans (by simpa [jm, jp, add_assoc]
              using hle)
          · have hi_end : i.val = L.length - 1 := by have := i.isLt; omega
            have hle := hpair_le ⟨L.length - 2, by omega⟩ ⟨L.length - 1, by omega⟩ (by dsimp; omega)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by dsimp; omega))⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Fin.ext hi_end.symm)⟩)
            exact (hdegEnd (by simpa [Fin.getElem_fin, hi_end] using h2)).trans hle
      exact isEdgeReachable_of_commonNeighbors hadj S hS_adj (by omega)
  have hstep : ∀ (r : Fin (L.length - 1))
      (u : Fin L[(⟨r.val, by have := r.isLt; omega⟩ : Fin L.length)])
      (v : Fin L[(⟨r.val + 1, by have := r.isLt; omega⟩ : Fin L.length)]),
      (cliqueListSeqSum L).IsEdgeReachable lam
        ⟨⟨r.val, by have := r.isLt; omega⟩, u⟩
        ⟨⟨r.val + 1, by have := r.isLt; omega⟩, v⟩ := by
    intro r u v F hF
    let r0 : Fin L.length := ⟨r.val, by have := r.isLt; omega⟩
    let r1 : Fin L.length := ⟨r.val + 1, by have := r.isLt; omega⟩
    have hex_edge : ∃ (x₀ : Fin L[r0]) (y₀ : Fin L[r1]),
        s((⟨r0, x₀⟩ : V), (⟨r1, y₀⟩ : V)) ∉ F := by
      by_contra hall
      let f : Fin L[r0] × Fin L[r1] → Sym2 V := fun p ↦ s(⟨r0, p.1⟩, ⟨r1, p.2⟩)
      have hfinj : Function.Injective f := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy; simp only [f, Sym2.eq_iff] at hxy
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, _⟩
        · cases eq_of_heq (Sigma.mk.inj h1).2; cases eq_of_heq (Sigma.mk.inj h2).2; rfl
        · have := congrArg (fun z ↦ z.1.val) h1; dsimp [r0, r1] at this; omega
      have hle : (Set.range f).encard ≤ F.encard := Set.encard_le_encard
        (by rintro _ ⟨⟨x, y⟩, rfl⟩; by_contra hnot; exact hall ⟨x, y, hnot⟩)
      rw [hfinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin] at hle
      have hlt : L[r0] * L[r1] < lam := Nat.cast_lt.mp (hle.trans_lt hF)
      have := hmul r; dsimp [r0, r1] at hlt; omega
    obtain ⟨x₀, y₀, hxy_not⟩ := hex_edge
    have hadj01 : ((cliqueListSeqSum L).deleteEdges F).Adj ⟨r0, x₀⟩ ⟨r1, y₀⟩ :=
      deleteEdges_adj.mpr ⟨(cliqueListSeqSum_def L).symm ▸ cliqueSeqSum_adj_iff.mpr
        ⟨fun h ↦ by have := congrArg (fun z ↦ z.1.val) h; dsimp [r0, r1] at this; omega,
          Or.inr (Or.inl rfl)⟩, hxy_not⟩
    exact (hsame r0 u x₀ hF).trans (hadj01.reachable.trans (hsame r1 y₀ v hF))
  have hchain : ∀ (d : ℕ) {i j : Fin L.length} (u : Fin L[i]) (v : Fin L[j]),
      i.val + d = j.val → (cliqueListSeqSum L).IsEdgeReachable lam ⟨i, u⟩ ⟨j, v⟩ := by
    intro d; induction d with
    | zero => intro i j u v hij; obtain rfl : i = j := Fin.ext (by omega); exact hsame i u v
    | succ d ih =>
      intro i j u v hij
      let i' : Fin L.length := ⟨i.val + 1, by have := j.isLt; omega⟩
      exact (hstep ⟨i.val, by have := j.isLt; omega⟩ u ⟨0, hpos i'⟩).trans
        (ih _ v (by dsimp [i']; omega))
  rintro ⟨i, x⟩ ⟨j, y⟩; rcases le_total i.val j.val with hij | hji
  · exact hchain (j.val - i.val) x y (by omega)
  · exact (hchain (i.val - j.val) y x (by omega)).symm

/-- Block-size list for the `λ = 4` comparison family `K_1 + K_4 + [K_2]^{l₂} + K_{a₂} + K_{b₂}`
(`main.tex`, line 872, `arXiv:2405.15058v1`). -/
def lambdaFourK2Blocks (l₂ a₂ b₂ : ℕ) : List ℕ :=
  [1, 4] ++ repeatBlocks [2] l₂ ++ [a₂, b₂]

/-- Definitional unfolding of `lambdaFourK2Blocks`. -/
theorem lambdaFourK2Blocks_def (l₂ a₂ b₂ : ℕ) :
    lambdaFourK2Blocks l₂ a₂ b₂ = [1, 4] ++ repeatBlocks [2] l₂ ++ [a₂, b₂] := by rfl

private lemma repeatBlocks_singleton_succ (c l : ℕ) :
    repeatBlocks [c] (l + 1) = c :: repeatBlocks [c] l := by
  simp [repeatBlocks_def, List.replicate_succ]

private lemma card_edgeFinset_cliqueListSeqSum_congr {L₁ L₂ : List ℕ} (h : L₁ = L₂)
    [DecidableRel (cliqueListSeqSum L₁).Adj] [DecidableRel (cliqueListSeqSum L₂).Adj] :
    (cliqueListSeqSum L₁).edgeFinset.card = (cliqueListSeqSum L₂).edgeFinset.card := by
  subst h; simp only [card_edgeFinset_cliqueListSeqSum]

private lemma card_edgeFinset_cons_cons (x y : ℕ) (L : List ℕ)
    [DecidableRel (cliqueListSeqSum (x :: y :: L)).Adj]
    [DecidableRel (cliqueListSeqSum (y :: L)).Adj] :
    (cliqueListSeqSum (x :: y :: L)).edgeFinset.card =
      x.choose 2 + x * y + (cliqueListSeqSum (y :: L)).edgeFinset.card := by
  rw [card_edgeFinset_cliqueListSeqSum, card_edgeFinset_cliqueListSeqSum]
  have h1 : ∑ i : Fin (x :: y :: L).length, (x :: y :: L)[i].choose 2 =
      x.choose 2 + ∑ i : Fin (y :: L).length, (y :: L)[i].choose 2 := by
    simpa using Fin.sum_univ_succ (fun i : Fin (L.length + 2) ↦ (x :: y :: L)[i].choose 2)
  have h2 : ∑ i : Fin ((x :: y :: L).length - 1),
      (x :: y :: L)[i.val] * (x :: y :: L)[i.val + 1] =
      x * y + ∑ i : Fin ((y :: L).length - 1), (y :: L)[i.val] * (y :: L)[i.val + 1] := by
    simpa using Fin.sum_univ_succ (fun i : Fin (L.length + 1) ↦
      (x :: y :: L)[i.val]'(by simp) * (x :: y :: L)[i.val + 1]'(by simp; omega))
  rw [h1, h2]; ring

private lemma card_edgeFinset_repeatTwo_tail (a₂ b₂ : ℕ) :
    ∀ (l : ℕ) [DecidableRel (cliqueListSeqSum (repeatBlocks [2] l ++ [a₂, b₂])).Adj],
      (cliqueListSeqSum (repeatBlocks [2] l ++ [a₂, b₂])).edgeFinset.card =
        (if l = 0 then 0 else 5 * l - 4 + 2 * a₂) + (a₂ + b₂).choose 2
  | 0, _ => by
    classical
    rw [card_edgeFinset_cliqueListSeqSum_congr (L₂ := [a₂, b₂]) (by simp [repeatBlocks_def]),
      card_edgeFinset_cliqueListSeqSum]; simp [Fin.sum_univ_two, choose_two_add]
  | l + 1, _ => by
    classical
    have hcons : repeatBlocks [2] (l + 1) ++ [a₂, b₂] =
        2 :: (repeatBlocks [2] l ++ [a₂, b₂]) := by simp [repeatBlocks_singleton_succ]
    have hrest : repeatBlocks [2] l ++ [a₂, b₂] =
        (if l = 0 then a₂ else 2) :: (repeatBlocks [2] l ++ [a₂, b₂]).tail := by
      cases l with | zero => simp [repeatBlocks_def] | succ l => simp [repeatBlocks_singleton_succ]
    have hstep : (cliqueListSeqSum (2 :: (repeatBlocks [2] l ++ [a₂, b₂]))).edgeFinset.card =
        1 + 2 * (if l = 0 then a₂ else 2) +
          (cliqueListSeqSum (repeatBlocks [2] l ++ [a₂, b₂])).edgeFinset.card := by
      rw [card_edgeFinset_cliqueListSeqSum_congr (congrArg (2 :: ·) hrest),
        card_edgeFinset_cons_cons, card_edgeFinset_cliqueListSeqSum_congr hrest.symm,
        show (2 : ℕ).choose 2 = 1 by decide]
    rw [card_edgeFinset_cliqueListSeqSum_congr hcons, hstep, card_edgeFinset_repeatTwo_tail a₂ b₂ l]
    cases l with
    | zero => simp
    | succ l => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; omega

private lemma weighted_sum_congr {L₁ L₂ : List ℕ} (h : L₁ = L₂) :
    ∑ j : Fin L₁.length, j.val * L₁[j] = ∑ j : Fin L₂.length, j.val * L₂[j] := by subst h; rfl

private lemma weighted_sum_cons (x : ℕ) (L : List ℕ) :
    ∑ j : Fin (x :: L).length, j.val * (x :: L)[j] =
      L.sum + ∑ j : Fin L.length, j.val * L[j] := by
  have hstep : ∑ j : Fin (x :: L).length, j.val * (x :: L)[j] =
      ∑ j : Fin L.length, (j.val + 1) * L[j] := by
    simpa using Fin.sum_univ_succ (fun j : Fin (L.length + 1) ↦ j.val * (x :: L)[j])
  have hsplit : ∀ j : Fin L.length, (j.val + 1) * L[j] = L[j] + j.val * L[j] := fun _ ↦ by ring
  rw [hstep]; simp_rw [hsplit, Finset.sum_add_distrib]; congr 1; exact Fin.sum_univ_getElem L

private lemma weighted_sum_repeatTwo_tail (a₂ b₂ : ℕ) :
    ∀ l : ℕ, ∑ j : Fin (repeatBlocks [2] l ++ [a₂, b₂]).length,
        j.val * (repeatBlocks [2] l ++ [a₂, b₂])[j] = l ^ 2 - l + l * (a₂ + b₂) + b₂
  | 0 => by
    rw [weighted_sum_congr (L₂ := [a₂, b₂]) (by simp [repeatBlocks_def])]; simp [Fin.sum_univ_two]
  | l + 1 => by
    have hcons : repeatBlocks [2] (l + 1) ++ [a₂, b₂] =
        2 :: (repeatBlocks [2] l ++ [a₂, b₂]) := by simp [repeatBlocks_singleton_succ]
    have hle1 : l ≤ l ^ 2 := by rw [sq]; cases l with | zero => simp | succ m => nlinarith
    rw [weighted_sum_congr hcons, weighted_sum_cons, weighted_sum_repeatTwo_tail a₂ b₂ l,
      List.sum_append, sum_repeatBlocks]
    simp only [List.sum_cons, List.sum_nil, add_zero]; zify [hle1, show l + 1 ≤ (l + 1) ^ 2 by
      nlinarith]; ring

private lemma maxTransmission_eq_tr0_of_sum {L : List ℕ} (hlen : 3 ≤ L.length)
    (hpos : ∀ i : Fin L.length, 0 < L[i]) (h0 : L[0]'(by omega) = 1)
    (hge : L[L.length - 1]'(by omega) - 1 + (L.length - 1) * L.sum ≤
      2 * ∑ j : Fin L.length, j.val * L[j]) :
    (cliqueListSeqSum L).maxTransmission = ∑ j : Fin L.length, j.val * L[j] := by
  have ht0 : (cliqueListSeqSum L).transmission ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩ =
      ∑ j : Fin L.length, j.val * L[j] := by
    rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos]
    have h0' : L[(⟨0, by omega⟩ : Fin L.length)] = 1 := h0
    rw [h0', Nat.sub_self, zero_add]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  have htEnd : (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ =
      L[L.length - 1]'(by omega) - 1 + ∑ j : Fin L.length, (L.length - 1 - j.val) * L[j] := by
    rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos]; dsimp only
    change L[L.length - 1] - 1 + _ = _; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; have := j.isLt; omega
  have hsum_pair : (∑ j : Fin L.length, j.val * L[j]) +
      (∑ j : Fin L.length, (L.length - 1 - j.val) * L[j]) = (L.length - 1) * L.sum := by
    rw [← Finset.sum_add_distrib, ← Fin.sum_univ_getElem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, Nat.add_sub_cancel' (by have := j.isLt; omega)]; rfl
  have hend_le : (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ ≤
      (cliqueListSeqSum L).transmission ⟨⟨0, by omega⟩, ⟨0, hpos _⟩⟩ := by rw [ht0, htEnd]; omega
  refine le_antisymm ?_ (ht0 ▸ (cliqueListSeqSum L).transmission_le_maxTransmission _)
  rw [maxTransmission_def]; refine Finset.sup_le fun w _ ↦ ?_
  by_cases hw0 : w.1.val = 0
  · rw [← ht0, cliqueListSeqSum_def, transmission_cliqueSeqSum hpos,
      transmission_cliqueSeqSum hpos]; simp [show w.1 = ⟨0, by omega⟩ from Fin.ext hw0]
  · by_cases hwk : w.1.val = L.length - 1
    · have heq : (cliqueListSeqSum L).transmission w =
          (cliqueListSeqSum L).transmission ⟨⟨L.length - 1, by omega⟩, ⟨0, hpos _⟩⟩ := by
        rw [cliqueListSeqSum_def, transmission_cliqueSeqSum hpos,
          transmission_cliqueSeqSum hpos]
        simp [show w.1 = ⟨L.length - 1, by omega⟩ from Fin.ext hwk]
      exact (heq ▸ hend_le).trans_eq ht0
    · have hlt := transmission_cliqueSeqSum_lt_endpoint_max hlen hpos (Nat.pos_of_ne_zero hw0)
        (by have := w.1.isLt; omega) w.2
      rw [← cliqueListSeqSum_def] at hlt
      exact hlt.le.trans ((max_le le_rfl hend_le).trans_eq ht0)

private lemma repeatBlocks_one_four_elem :
    ∀ (l idx : ℕ) (h : idx < (repeatBlocks [1, 4] l).length),
      (repeatBlocks [1, 4] l)[idx] = if idx % 2 = 0 then 1 else 4
  | 0, idx, h => by rw [length_repeatBlocks] at h; simp at h
  | l + 1, 0, _ => by simp [repeatBlocks_def, List.replicate_succ]
  | l + 1, 1, _ => by simp [repeatBlocks_def, List.replicate_succ]
  | l + 1, idx + 2, h => by
    have hcons : repeatBlocks [1, 4] (l + 1) = 1 :: 4 :: repeatBlocks [1, 4] l := by
      simp [repeatBlocks_def, List.replicate_succ]
    have hlt : idx < (repeatBlocks [1, 4] l).length := by
      rw [length_repeatBlocks] at h ⊢; simp at h ⊢; omega
    simp only [hcons, List.getElem_cons_succ, Nat.add_mod_right idx 2,
      repeatBlocks_one_four_elem l idx hlt]

private lemma weighted_sum_one_four :
    ∀ (l : ℕ) (tail : List ℕ),
      ∑ j : Fin (repeatBlocks [1, 4] l ++ tail).length,
          j.val * (repeatBlocks [1, 4] l ++ tail)[j] =
        5 * l ^ 2 - l + 2 * l * tail.sum + ∑ j : Fin tail.length, j.val * tail[j]
  | 0, tail => by rw [weighted_sum_congr (L₂ := tail) (by simp [repeatBlocks_def])]; simp
  | l + 1, tail => by
    have hcons : repeatBlocks [1, 4] (l + 1) ++ tail =
        1 :: 4 :: (repeatBlocks [1, 4] l ++ tail) := by simp [repeatBlocks_def, List.replicate_succ]
    rw [weighted_sum_congr hcons, weighted_sum_cons, weighted_sum_cons, List.sum_cons,
      weighted_sum_one_four l tail, List.sum_append, sum_repeatBlocks]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    zify [le_add_one_mul_sq 4 l, le_add_one_mul_sq 4 (l + 1)]; ring

/-- Exact invariants, `4`-edge-connectivity, and `n / 5 - 2 * m / (5 * (n - 1)) + O(1)` remoteness
formula for `[K_1 + K_4]^{l₁} + K_{a₁} + K_{b₁}` (`g1Blocks 4 l₁ a₁ b₁`, `main.tex` lines 869–871,
`arXiv:2405.15058v1`). -/
theorem remoteness_g1Blocks_four {l₁ a₁ b₁ : ℕ} (hl₁ : 1 ≤ l₁) (ha₁ : 1 ≤ a₁) (hb₁ : 1 ≤ b₁)
    (hab₁ : 4 ≤ a₁ * b₁) (hsum₁ : 5 ≤ a₁ + b₁)
    [DecidableRel (cliqueListSeqSum (g1Blocks 4 l₁ a₁ b₁)).Adj] :
    let H₁ := cliqueListSeqSum (g1Blocks 4 l₁ a₁ b₁)
    let n := 5 * l₁ + a₁ + b₁
    let m := H₁.edgeFinset.card
    H₁.IsEdgeConnected 4 ∧
    Fintype.card (Σ i : Fin (g1Blocks 4 l₁ a₁ b₁).length, Fin (g1Blocks 4 l₁ a₁ b₁)[i]) = n ∧
    m = 14 * l₁ - 4 + (a₁ + b₁).choose 2 + 4 * a₁ ∧
    H₁.maxTransmission = 5 * l₁ ^ 2 - l₁ + 2 * l₁ * (a₁ + b₁) + b₁ ∧
    ∃ ε₁ : ℝ, 1 < ε₁ ∧ ε₁ < 8 / 5 ∧
      H₁.remoteness = (n : ℝ) / 5 - 2 * (m : ℝ) / (5 * ((n : ℝ) - 1)) + ε₁ := by
  intro H₁ n m; let L := g1Blocks 4 l₁ a₁ b₁
  have hlen : L.length = 2 * l₁ + 2 := by simp [L, g1Blocks_def]; omega
  have hget : ∀ idx (h : idx < L.length), L[idx] =
      if idx < 2 * l₁ then (if idx % 2 = 0 then 1 else 4)
      else if idx = 2 * l₁ then a₁ else b₁ := by
    intro idx h
    have hrep_len : (repeatBlocks [1, 4] l₁).length = 2 * l₁ := by simp; omega
    rw [getElem_congr_list (g1Blocks_def 4 l₁ a₁ b₁) idx h]
    by_cases hlt : idx < 2 * l₁
    · rw [List.getElem_append_left (by omega), repeatBlocks_one_four_elem l₁ idx (by omega)]
      simp [hlt]
    · rw [List.getElem_append_right (by omega)]; simp only [hlt, ↓reduceIte, hrep_len]
      by_cases heq : idx = 2 * l₁
      · subst heq; simp
      · simp [heq, show idx - 2 * l₁ = 1 by omega]
  have hpos : ∀ i : Fin L.length, 0 < L[i] := fun i ↦ by
    rw [Fin.getElem_fin, hget i.val i.isLt]; split_ifs <;> omega
  have hec : H₁.IsEdgeConnected 4 := by
    refine isEdgeConnected_cliqueListSeqSum_of_deg (L := L) (lam := 4) (by omega) hpos
      (fun r ↦ ?_) (fun h2 ↦ ?_) (fun _ ↦ ?_) (fun i hi0 hik h2 ↦ ?_)
    · have hr := r.isLt; rw [hget r.val (by omega), hget (r.val + 1) (by omega)]
      split_ifs <;> (first | exact hab₁ | omega)
    · rw [hget 0 (by omega)] at h2; split_ifs at h2 <;> omega
    · rw [hget (L.length - 2) (by omega), hget (L.length - 1) (by omega)]; split_ifs <;> omega
    · rw [hget (i.val - 1) (by omega), hget i.val i.isLt, hget (i.val + 1) hik]; split_ifs <;> omega
  have hverts : Fintype.card (Σ i : Fin L.length, Fin L[i]) = n := by
    simpa [L, n] using card_g1Blocks_verts 4 l₁ a₁ b₁
  have hedges : m = 14 * l₁ - 4 + (a₁ + b₁).choose 2 + 4 * a₁ := by
    have he := card_edgeFinset_g1Blocks 4 l₁ a₁ b₁ hl₁
    rw [show (4 : ℕ).choose 2 = 6 by decide, show l₁ * (6 + 2 * 4) = 14 * l₁ by ring] at he
    exact he
  have htr : H₁.maxTransmission = 5 * l₁ ^ 2 - l₁ + 2 * l₁ * (a₁ + b₁) + b₁ := by
    have hw : ∑ j : Fin L.length, j.val * L[j] = 5 * l₁ ^ 2 - l₁ + 2 * l₁ * (a₁ + b₁) + b₁ := by
      rw [weighted_sum_congr (g1Blocks_def 4 l₁ a₁ b₁), weighted_sum_one_four]
      simp [Fin.sum_univ_two]
    rw [maxTransmission_eq_tr0_of_sum (L := L) (by omega) hpos
      (by rw [hget 0 (by omega)]; split_ifs <;> omega) ?_, hw]
    have hsumL : L.sum = 5 * l₁ + a₁ + b₁ := by rw [← card_cliqueListSeqSum_verts, hverts]
    have hendL : L[L.length - 1]'(by omega) = b₁ := by rw [hget _ (by omega)]; split_ifs <;> omega
    rw [hw, hsumL, hendL, hlen, show 2 * l₁ + 2 - 1 = 2 * l₁ + 1 by omega]
    zify [le_add_one_mul_sq 4 l₁, hb₁]; nlinarith
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 10 ≤ n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let ε₁ : ℝ := H₁.remoteness - ((n : ℝ) / 5 - 2 * (m : ℝ) / (5 * ((n : ℝ) - 1)))
  have hnR_eq : (n : ℝ) = 5 * (l₁ : ℝ) + (a₁ : ℝ) + (b₁ : ℝ) := by dsimp [n]; push_cast; ring
  have h5ε : 5 * ((n : ℝ) - 1) * ε₁ =
      8 * ((n : ℝ) - 1) - (12 * (l₁ : ℝ) + 3 * (b₁ : ℝ)) := by
    dsimp only [ε₁]; rw [remoteness_def, hverts, htr]; field_simp [hn1_pos.ne']
    have htrR : ((5 * l₁ ^ 2 - l₁ + 2 * l₁ * (a₁ + b₁) + b₁ : ℕ) : ℝ) =
        5 * (l₁ : ℝ) ^ 2 - (l₁ : ℝ) + 2 * (l₁ : ℝ) * ((a₁ : ℝ) + (b₁ : ℝ)) + (b₁ : ℝ) := by
      push_cast [le_add_one_mul_sq 4 l₁]; ring
    have hmR : (m : ℝ) = (28 * (l₁ : ℝ) - 8 +
        ((a₁ : ℝ) + (b₁ : ℝ)) * ((a₁ : ℝ) + (b₁ : ℝ) - 1) + 8 * (a₁ : ℝ)) / 2 := by
      have hm1 : (m : ℝ) = 14 * (l₁ : ℝ) - 4 + (((a₁ + b₁).choose 2 : ℕ) : ℝ) + 4 * (a₁ : ℝ) := by
        rw [hedges]; push_cast [show 4 ≤ 14 * l₁ by omega]; ring
      have hch := two_mul_choose_two_real (a₁ + b₁); push_cast at hch; linarith
    rw [htrR, hmR, hnR_eq]; ring
  have hlR : (1 : ℝ) ≤ l₁ := by exact_mod_cast hl₁
  have haR : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
  have hbR : (1 : ℝ) ≤ b₁ := by exact_mod_cast hb₁
  exact ⟨hec, hverts, hedges, htr, ε₁, by nlinarith,
    by rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)]; nlinarith, by dsimp [ε₁]; ring⟩

/-- Exact invariants, `4`-edge-connectivity, and `n / 4 - m / (2 * (n - 1)) + O(1)` remoteness
formula for `K_1 + K_4 + [K_2]^{l₂} + K_{a₂} + K_{b₂}` (`lambdaFourK2Blocks l₂ a₂ b₂`, `main.tex`
lines 872–875, `arXiv:2405.15058v1`). -/
theorem remoteness_lambdaFourK2Blocks {l₂ a₂ b₂ : ℕ} (hl₂ : 1 ≤ l₂) (ha₂ : 2 ≤ a₂) (hb₂ : 1 ≤ b₂)
    (hab₂ : 4 ≤ a₂ * b₂) (hsum₂ : 5 ≤ a₂ + b₂)
    [DecidableRel (cliqueListSeqSum (lambdaFourK2Blocks l₂ a₂ b₂)).Adj] :
    let H₂ := cliqueListSeqSum (lambdaFourK2Blocks l₂ a₂ b₂)
    let n := 5 + 2 * l₂ + a₂ + b₂
    let m := H₂.edgeFinset.card
    H₂.IsEdgeConnected 4 ∧
    Fintype.card (Σ i : Fin (lambdaFourK2Blocks l₂ a₂ b₂).length,
      Fin (lambdaFourK2Blocks l₂ a₂ b₂)[i]) = n ∧
    m = 14 + 5 * l₂ + 2 * a₂ + (a₂ + b₂).choose 2 ∧
    H₂.maxTransmission = 4 + l₂ ^ 2 + 3 * l₂ + (l₂ + 2) * (a₂ + b₂) + b₂ ∧
    ∃ ε₂ : ℝ, 1 / 2 < ε₂ ∧ ε₂ < 3 / 2 ∧
      H₂.remoteness = (n : ℝ) / 4 - (m : ℝ) / (2 * ((n : ℝ) - 1)) + ε₂ := by
  intro H₂ n m; let L := lambdaFourK2Blocks l₂ a₂ b₂
  have hlen : L.length = l₂ + 4 := by simp [L, lambdaFourK2Blocks_def]
  have htail_get : ∀ (l idx : ℕ) (h : idx < (repeatBlocks [2] l ++ [a₂, b₂]).length),
      (repeatBlocks [2] l ++ [a₂, b₂])[idx] =
        if idx < l then 2 else if idx = l then a₂ else b₂ := by
    intro l; induction l with
    | zero =>
      intro idx h
      rw [getElem_congr_list (by simp [repeatBlocks_def] :
        repeatBlocks [2] 0 ++ [a₂, b₂] = [a₂, b₂]) idx h]
      rcases idx with _ | _ | _ <;> [simp; simp; simp [repeatBlocks_def] at h]
    | succ l ih =>
      intro idx h
      have hcons : repeatBlocks [2] (l + 1) ++ [a₂, b₂] =
          2 :: (repeatBlocks [2] l ++ [a₂, b₂]) := by simp [repeatBlocks_singleton_succ]
      rw [getElem_congr_list hcons idx h]; rcases idx with _ | idx'
      · simp
      · rw [List.getElem_cons_succ, ih idx' (by rw [hcons] at h; simp at h ⊢; omega)]; simp
  have hget : ∀ idx (h : idx < L.length), L[idx] =
      if idx = 0 then 1 else if idx = 1 then 4
      else if idx < l₂ + 2 then 2 else if idx = l₂ + 2 then a₂ else b₂ := by
    intro idx h
    have hL_eq : L = 1 :: 4 :: (repeatBlocks [2] l₂ ++ [a₂, b₂]) := by
      simp [L, lambdaFourK2Blocks_def]
    rw [getElem_congr_list hL_eq idx h]; rcases idx with _ | _ | idx'
    · simp
    · simp
    · rw [List.getElem_cons_succ, List.getElem_cons_succ,
        htail_get l₂ idx' (by rw [hlen] at h; simp; omega)]
      simp [show (idx' + 1 + 1 < l₂ + 2) ↔ (idx' < l₂) by omega]
  have hpos : ∀ i : Fin L.length, 0 < L[i] := fun i ↦ by
    rw [Fin.getElem_fin, hget i.val i.isLt]; split_ifs <;> omega
  have ha_at : L[l₂ + 2]'(by omega) = a₂ := by
    rw [hget (l₂ + 2) (by omega)]; simp [show l₂ + 2 ≠ 1 by omega]
  have hb_at : L[l₂ + 3]'(by omega) = b₂ := by
    rw [hget (l₂ + 3) (by omega)]; simp [show l₂ + 3 ≠ 1 by omega, show ¬ l₂ + 3 < l₂ + 2 by omega]
  have hec : H₂.IsEdgeConnected 4 := by
    refine isEdgeConnected_cliqueListSeqSum_of_deg (L := L) (lam := 4) (by omega) hpos
      (fun r ↦ ?_) (fun h2 ↦ ?_) (fun _ ↦ ?_) (fun i hi0 hik h2 ↦ ?_)
    · have hr : r.val < l₂ + 3 := by have := r.isLt; omega
      by_cases hr0 : r.val = 0
      · rw [hget r.val (by omega), hget (r.val + 1) (by omega)]; simp [hr0]
      · by_cases hr1 : r.val = 1
        · rw [hget r.val (by omega), hget (r.val + 1) (by omega)]
          simp [hr1, show 2 < l₂ + 2 by omega]
        · by_cases hr_lt : r.val + 1 < l₂ + 2
          · rw [hget r.val (by omega), hget (r.val + 1) (by omega)]
            simp [hr0, hr1, show r.val < l₂ + 2 by omega, hr_lt]
          · by_cases hr_eq : r.val + 1 = l₂ + 2
            · have h1 : L[r.val]'(by omega) = 2 := by
                rw [hget]; simp [hr0, hr1, show r.val < l₂ + 2 by omega]
              have h2 : L[r.val + 1]'(by omega) = a₂ := by simpa [hr_eq] using ha_at
              rw [h1, h2]; omega
            · have hr2 : r.val = l₂ + 2 := by omega
              have h1 : L[r.val]'(by omega) = a₂ := by simpa [hr2] using ha_at
              have h2 : L[r.val + 1]'(by omega) = b₂ := by
                simpa [show r.val + 1 = l₂ + 3 by omega] using hb_at
              rw [h1, h2]; exact hab₂
    · rw [hget 0 (by omega)] at h2; simp at h2
    · have h1 : L[L.length - 2]'(by omega) = a₂ := by
        simpa [show L.length - 2 = l₂ + 2 by omega] using ha_at
      have h2 : L[L.length - 1]'(by omega) = b₂ := by
        simpa [show L.length - 1 = l₂ + 3 by omega] using hb_at
      rw [h1, h2]; omega
    · have hik' : i.val + 1 < l₂ + 4 := by omega
      rw [hget (i.val - 1) (by omega), hget i.val i.isLt, hget (i.val + 1) hik]
      split_ifs <;> omega
  have hverts : Fintype.card (Σ i : Fin L.length, Fin L[i]) = n := by
    rw [card_cliqueListSeqSum_verts]; dsimp [n]; simp [L, lambdaFourK2Blocks_def, sum_repeatBlocks]
    ring
  have hedges : m = 14 + 5 * l₂ + 2 * a₂ + (a₂ + b₂).choose 2 := by
    classical
    have hL_eq : L = 1 :: 4 :: (repeatBlocks [2] l₂ ++ [a₂, b₂]) := by
      simp [L, lambdaFourK2Blocks_def]
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl₂
    have hrest : repeatBlocks [2] (1 + l') ++ [a₂, b₂] =
        2 :: (repeatBlocks [2] l' ++ [a₂, b₂]) := by
      rw [Nat.add_comm 1 l']; simp [repeatBlocks_singleton_succ]
    have hstep1 : m =
        4 + (cliqueListSeqSum (4 :: (repeatBlocks [2] (1 + l') ++ [a₂, b₂]))).edgeFinset.card := by
      dsimp [m, H₂]
      rw [card_edgeFinset_cliqueListSeqSum_congr hL_eq, card_edgeFinset_cons_cons,
        show (1 : ℕ).choose 2 = 0 by decide]
    have hstep2 :
        (cliqueListSeqSum (4 :: (repeatBlocks [2] (1 + l') ++ [a₂, b₂]))).edgeFinset.card =
          14 + (cliqueListSeqSum (repeatBlocks [2] (1 + l') ++ [a₂, b₂])).edgeFinset.card := by
      rw [card_edgeFinset_cliqueListSeqSum_congr (congrArg (4 :: ·) hrest),
        card_edgeFinset_cons_cons, card_edgeFinset_cliqueListSeqSum_congr hrest.symm,
        show (4 : ℕ).choose 2 = 6 by decide]
    rw [hstep1, hstep2, card_edgeFinset_repeatTwo_tail]
    simp only [show 1 + l' ≠ 0 by omega, ↓reduceIte]; omega
  have htr : H₂.maxTransmission = 4 + l₂ ^ 2 + 3 * l₂ + (l₂ + 2) * (a₂ + b₂) + b₂ := by
    have hw : ∑ j : Fin L.length, j.val * L[j] =
        4 + l₂ ^ 2 + 3 * l₂ + (l₂ + 2) * (a₂ + b₂) + b₂ := by
      have hL_eq : L = 1 :: 4 :: (repeatBlocks [2] l₂ ++ [a₂, b₂]) := by
        simp [L, lambdaFourK2Blocks_def]
      rw [weighted_sum_congr hL_eq, weighted_sum_cons, weighted_sum_cons, List.sum_cons,
        weighted_sum_repeatTwo_tail, List.sum_append, sum_repeatBlocks]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      zify [show l₂ ≤ l₂ ^ 2 by rw [sq]; nlinarith]; ring
    rw [maxTransmission_eq_tr0_of_sum (L := L) (by omega) hpos
      (by rw [hget 0 (by omega)]; split_ifs <;> omega) ?_, hw]
    have hsumL : L.sum = 5 + 2 * l₂ + a₂ + b₂ := by rw [← card_cliqueListSeqSum_verts, hverts]
    have hendL : L[L.length - 1]'(by omega) = b₂ := by rw [hget _ (by omega)]; split_ifs <;> omega
    rw [hw, hsumL, hendL, hlen, show l₂ + 4 - 1 = l₂ + 3 by omega]; zify [hb₂]; nlinarith
  have hnR : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 12 ≤ n by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let ε₂ : ℝ := 1 / 2 + 4 / ((n : ℝ) - 1)
  refine ⟨hec, hverts, hedges, htr, ε₂, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < 4 / ((n : ℝ) - 1) := div_pos (by norm_num) hn1_pos; dsimp [ε₂]; linarith
  · have : 4 / ((n : ℝ) - 1) < 1 := by rw [div_lt_one hn1_pos]; linarith
    dsimp [ε₂]; linarith
  · dsimp only [ε₂]; rw [remoteness_def, hverts, htr]; field_simp [hn1_pos.ne']
    have hmR : (m : ℝ) = (28 + 10 * (l₂ : ℝ) + 4 * (a₂ : ℝ) +
          ((a₂ : ℝ) + (b₂ : ℝ)) * ((a₂ : ℝ) + (b₂ : ℝ) - 1)) / 2 := by
      have hm1 : (m : ℝ) =
          14 + 5 * (l₂ : ℝ) + 2 * (a₂ : ℝ) + (((a₂ + b₂).choose 2 : ℕ) : ℝ) := by
        rw [hedges]; push_cast; ring
      have hch := two_mul_choose_two_real (a₂ + b₂); push_cast at hch; linarith
    have hnR_eq : (n : ℝ) = 5 + 2 * (l₂ : ℝ) + (a₂ : ℝ) + (b₂ : ℝ) := by dsimp [n]; push_cast; ring
    push_cast; rw [hmR, hnR_eq]; ring

/-- Concrete `λ = 4` witness (`(n, m) = (16, 51)`) demonstrating the closing remark of Section 4:
`H₁ = cliqueListSeqSum (g1Blocks 4 2 3 3)` (`[K_1 + K_4]^2 + K_3 + K_3`) and
`H₂ = cliqueListSeqSum (lambdaFourK2Blocks 2 3 4)` (`K_1 + K_4 + [K_2]^2 + K_3 + K_4`) are both
`4`-edge-connected of the exact same order `16` and exact same size `51`, yet
`H₁.remoteness = 3 < 46 / 15 = H₂.remoteness`. -/
theorem lambda_four_g1_not_max_remoteness :
    let H₁ := cliqueListSeqSum (g1Blocks 4 2 3 3)
    let H₂ := cliqueListSeqSum (lambdaFourK2Blocks 2 3 4)
    ∃ (_ : DecidableRel H₁.Adj) (_ : DecidableRel H₂.Adj),
      H₁.IsEdgeConnected 4 ∧
      H₂.IsEdgeConnected 4 ∧
      Fintype.card (Σ i : Fin (g1Blocks 4 2 3 3).length, Fin (g1Blocks 4 2 3 3)[i]) = 16 ∧
      Fintype.card (Σ i : Fin (lambdaFourK2Blocks 2 3 4).length,
        Fin (lambdaFourK2Blocks 2 3 4)[i]) = 16 ∧
      H₁.edgeFinset.card = 51 ∧
      H₂.edgeFinset.card = 51 ∧
      H₁.remoteness = 3 ∧
      H₂.remoteness = 46 / 15 ∧
      H₁.remoteness < H₂.remoteness := by
  intro H₁ H₂
  let _ : DecidableRel H₁.Adj := Classical.decRel _
  let _ : DecidableRel H₂.Adj := Classical.decRel _
  refine ⟨inferInstance, inferInstance, ?_⟩
  obtain ⟨hec1, hcard1, hedges1, htr1, _⟩ :=
    remoteness_g1Blocks_four (l₁ := 2) (a₁ := 3) (b₁ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hec2, hcard2, hedges2, htr2, _⟩ :=
    remoteness_lambdaFourK2Blocks (l₂ := 2) (a₂ := 3) (b₂ := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hm1 : H₁.edgeFinset.card = 51 := hedges1.trans (by decide)
  have hm2 : H₂.edgeFinset.card = 51 := hedges2.trans (by decide)
  have hr1 : H₁.remoteness = 3 := by rw [remoteness_def, hcard1, htr1]; norm_num
  have hr2 : H₂.remoteness = 46 / 15 := by rw [remoteness_def, hcard2, htr2]; norm_num
  exact ⟨hec1, hec2, hcard1, hcard2, hm1, hm2, hr1, hr2, by rw [hr1, hr2]; norm_num⟩

end Papers.arxiv_2405_15058
