module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02407.SparseAndDPI

/-!
# SDPI Codes, Repaired Theorem 8, Corollary 9, and Arbitrary Unit Embeddings

Formalization of Sections IV.C–IV.D and V.C of Uy and Gangloff (`arXiv:2410.02407v1`) and
Section VI of the Supplemental Material under standard Lean axioms:
- Theorem 8 same-kind (`sdpi_condC2Pair_same_kind`), repaired Theorem 8
  (`sdpi_condC2Pair_eq_pair`), full `(C2)` (`sdpi_condC2`), and counterexample refuting literal
  Theorem 8 without `(QF1)` at `d = 3`, `N = 10` (`literal_theorem8_counterexample`).
- Corollary 9 (`sdpi_qecc_of_qf`) and `(QF1)` necessary condition (`qf1_necessary_pos_neg`).
- Section V.C generalizations for arbitrary `η ∈ (ZMod d)ˣ` / `Nat.Coprime N d`:
  `opZ_codeWord_of_unit`, `reduced_kl_conditions_of_coprime`, `reduced_kl_conditions_of_unit`,
  `sdpi_qecc_of_qf_of_coprime`, `sdpi_qecc_of_qf_of_unit`.

## Formalization Notes

- Literal Theorem 8 (`ms.tex:430–436`) omits `(QF1)`, which is required for the mixed-kind
  `(S, A)` and `(A, S)` cases of `CondC2Pair C Γ Υ p q p q`; `literal_theorem8_counterexample`
  disproves the unguarded literal statement at `d = 3`, `N = 10`, and `sdpi_condC2Pair_eq_pair`
  adds `(QF1)`.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix Papers.arxiv_2410_02407

/-! ### Section 1: Repaired Theorem 8 and literal Theorem 8 counterexample -/

private theorem inner_flipOp_offdiag_of_sparse {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hsp : IsSparse C)
    (Γ Υ : FlipKind) {p q : ZMod d} (hpq : p ≠ q) {i j : ZMod d} (hij : i ≠ j) :
    ⟪flipOp Γ p q (C (logicalKet i)), flipOp Υ p q (C (logicalKet j))⟫_ℂ = 0 := by
  refine codeWord_inner_eq_zero_of_support hC fun u hu v hv => ?_
  have hdist : 4 < l1Dist (shiftWeight u i) (shiftWeight v j) := by
    rw [l1Dist_shiftWeight_both]
    exact ((isSparse_iff C).mp hsp).2 u hu v hv (j - i) (Or.inr (sub_ne_zero.mpr hij.symm))
  exact inner_flipOp_flipOp_symUnitVec_eq_zero_of_lt Γ Υ hpq hpq hdist

private noncomputable def sdpiFlipDiag {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (a b : ZMod d) : ℝ :=
  ∑ u : WeightVec d N,
    codeWeight C u * (2 * (u.1 a : ℝ) * (u.1 b : ℝ) + (u.1 a : ℝ) + (u.1 b : ℝ))

private theorem sdpiFlipDiag_symm {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (a b : ZMod d) : sdpiFlipDiag C a b = sdpiFlipDiag C b a :=
  Finset.sum_congr rfl fun _ _ => by ring

private theorem sdpiFlipDiag_eq_moments {d N : ℕ} [NeZero d]
    (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) (x y : ZMod d) :
    sdpiFlipDiag C x y =
      2 * (∑ u : WeightVec d N, codeWeight C u * ((u.1 x : ℝ) * (u.1 y : ℝ))) +
      (∑ u : WeightVec d N, codeWeight C u * (u.1 x : ℝ)) +
      (∑ u : WeightVec d N, codeWeight C u * (u.1 y : ℝ)) := by
  dsimp only [sdpiFlipDiag]
  simp_rw [show ∀ u : WeightVec d N,
    codeWeight C u * (2 * (u.1 x : ℝ) * (u.1 y : ℝ) + (u.1 x : ℝ) + (u.1 y : ℝ)) =
      2 * (codeWeight C u * ((u.1 x : ℝ) * (u.1 y : ℝ))) + codeWeight C u * (u.1 x : ℝ) +
      codeWeight C u * (u.1 y : ℝ) from fun _ => by ring, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem inner_sameFlipOp_diag_eval {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hsp : IsSparse C)
    (Γ : FlipKind) {p q : ZMod d} (hpq : p ≠ q) (k : ZMod d) :
    ⟪flipOp Γ p q (C (logicalKet k)), flipOp Γ p q (C (logicalKet k))⟫_ℂ =
      ((sdpiFlipDiag C (p - k) (q - k) : ℝ) : ℂ) := by
  rw [inner_flipOp_flipOp_codeWord_of_sparse hC hsp Γ Γ hpq hpq k]
  dsimp only [sdpiFlipDiag]; push_cast
  refine Finset.sum_congr rfl fun u _ => ?_; congr 1
  cases Γ <;> [simp only [flipOp_sym, inner_opS_opS_symUnitVec_self hpq, shiftWeight_apply];
    simp only [flipOp_antisym, inner_opA_opA_symUnitVec_self hpq, shiftWeight_apply]] <;>
    (push_cast; ring)

/-- Same-kind part of Theorem 8 (`ms.tex:430–436`): for an SDPI code satisfying `(QF3)`,
`CondC2Pair C Γ Γ p q p q` holds for both `Γ = .sym` and `Γ = .antisym` without requiring
`(QF1)`. -/
theorem sdpi_condC2Pair_same_kind {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hsdpi : IsSDPI C)
    (hqf3 : QF3 C) (Γ : FlipKind) {p q : ℕ} (hpq : p < q) (hq : q < d) :
    CondC2Pair C Γ Γ p q p q := by
  have hsp : IsSparse C := ((isSDPI_iff C).mp hsdpi).1
  have hdpe : IsDPI C := ((isSDPI_iff C).mp hsdpi).2
  have hd2 : 2 ≤ d := by omega
  have hpqZ : (p : ZMod d) ≠ (q : ZMod d) :=
    zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq (ne_of_lt hpq)
  have hF_eval : ∀ {a b : ZMod d}, a ≠ b → sdpiFlipDiag C a b = sdpiFlipDiag C 0 1 := by
    intro a b hab
    by_cases hd3 : 3 ≤ d
    · have h01Z : (0 : ZMod d) ≠ 1 := by
        simpa using zmod_cast_ne_of_ne_lt (a := 0) (b := 1) (by omega) (by omega) (by omega)
      have h0_eq : ⟪opS (0 : ZMod d) 1 (C (logicalKet 0)),
          opS (0 : ZMod d) 1 (C (logicalKet 0))⟫_ℂ = ((sdpiFlipDiag C 0 1 : ℝ) : ℂ) := by
        simpa [flipOp_sym] using inner_sameFlipOp_diag_eval hC hsp .sym h01Z 0
      have h0sub : (0 : ZMod d) - ((d - 1 : ℕ) : ZMod d) = 1 := by
        have h := congrArg (Nat.cast (R := ZMod d)) (show d - 1 + 1 = d by omega)
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h
        linear_combination -h
      have h1sub : (1 : ZMod d) - ((d - 1 : ℕ) : ZMod d) = 2 := by linear_combination h0sub
      have hd1_eq : ⟪opS (0 : ZMod d) 1 (C (logicalKet ((d - 1 : ℕ) : ZMod d))),
          opS (0 : ZMod d) 1 (C (logicalKet ((d - 1 : ℕ) : ZMod d)))⟫_ℂ =
          ((sdpiFlipDiag C 1 2 : ℝ) : ℂ) := by
        simpa [flipOp_sym, h0sub, h1sub] using
          inner_sameFlipOp_diag_eval hC hsp .sym h01Z ((d - 1 : ℕ) : ZMod d)
      have hF01_12 : sdpiFlipDiag C 0 1 = sdpiFlipDiag C 1 2 :=
        Complex.ofReal_injective (h0_eq.symm.trans (((qf3_iff C).mp hqf3).trans hd1_eq))
      by_cases ha0 : a = 0
      · subst ha0; rw [sdpiFlipDiag_eq_moments, sdpiFlipDiag_eq_moments,
          dpi_moment2_zero_mul_eq hdpe hab.symm, dpi_moment1_eq hdpe hab.symm]
      · by_cases hb0 : b = 0
        · subst hb0; rw [sdpiFlipDiag_symm C a 0, sdpiFlipDiag_eq_moments,
            sdpiFlipDiag_eq_moments, dpi_moment2_zero_mul_eq hdpe ha0, dpi_moment1_eq hdpe ha0]
        · have h20 : (2 : ZMod d) ≠ 0 := by
            simpa using zmod_cast_ne_of_ne_lt (a := 2) (b := 0) (by omega) (by omega) (by omega)
          rw [hF01_12, sdpiFlipDiag_eq_moments, sdpiFlipDiag_eq_moments,
            dpi_moment2_mul_eq hd3 hdpe ha0 hb0 hab, dpi_moment1_eq hdpe ha0,
            dpi_moment1_eq hdpe hb0, dpi_moment1_eq hdpe h20]
    · have hd_eq2 : d = 2 := by omega
      subst hd_eq2
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact sdpiFlipDiag_symm C 1 0
      · exact absurd rfl hab
  rw [condC2Pair_iff]
  refine ⟨((sdpiFlipDiag C 0 1 : ℝ) : ℂ), fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [inner_sameFlipOp_diag_eval hC hsp Γ hpqZ i]
    exact congrArg Complex.ofReal (hF_eval (fun h => hpqZ (by linear_combination h)))
  · simp only [hij, ↓reduceIte]; exact inner_flipOp_offdiag_of_sparse hC hsp Γ Γ hpqZ hij

/-- Repaired Theorem 8 (`ms.tex:430–436`, `supplement.tex:574–658`): for an SDPI code satisfying
`(QF1)` and `(QF3)`, `CondC2Pair C Γ Υ p q p q` holds for all `Γ, Υ ∈ {.sym, .antisym}`. -/
theorem sdpi_condC2Pair_eq_pair {d N : ℕ} [NeZero d]
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hsdpi : IsSDPI C)
    (hqf1 : QF1 C) (hqf3 : QF3 C) (Γ Υ : FlipKind) {p q : ℕ} (hpq : p < q) (hq : q < d) :
    CondC2Pair C Γ Υ p q p q := by
  have hsp : IsSparse C := ((isSDPI_iff C).mp hsdpi).1
  have hdpe : IsDPI C := ((isSDPI_iff C).mp hsdpi).2
  have hpqZ : (p : ZMod d) ≠ (q : ZMod d) :=
    zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq (ne_of_lt hpq)
  have hSA : CondC2Pair C .sym .antisym p q p q := by
    rw [condC2Pair_iff]; refine ⟨0, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [inner_flipOp_flipOp_codeWord_of_sparse hC hsp .sym .antisym hpqZ hpqZ i]
      have hsum : ∑ u : WeightVec d N, (codeWeight C u : ℂ) *
            ⟪flipOp .sym (p : ZMod d) (q : ZMod d) (symUnitVec (shiftWeight u i)),
              flipOp .antisym (p : ZMod d) (q : ZMod d) (symUnitVec (shiftWeight u i))⟫_ℂ =
            Complex.I * ((∑ u : WeightVec d N, codeWeight C u *
              ((u.1 ((p : ZMod d) - i) : ℝ) - (u.1 ((q : ZMod d) - i) : ℝ)) : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [flipOp_sym, flipOp_antisym, inner_opS_opA_symUnitVec_self hpqZ,
          shiftWeight_apply]
        ring
      rw [hsum, dpi_qf1_moment_diff_eq_zero hC hdpe hqf1 ((p : ZMod d) - i) ((q : ZMod d) - i),
        Complex.ofReal_zero, mul_zero]
    · simp only [hij, ↓reduceIte]
      exact inner_flipOp_offdiag_of_sparse hC hsp .sym .antisym hpqZ hij
  cases Γ <;> cases Υ
  · exact sdpi_condC2Pair_same_kind hC hsdpi hqf3 .sym hpq hq
  · exact hSA
  · obtain ⟨c, hc⟩ := (condC2Pair_iff C .sym .antisym p q p q).mp hSA
    refine (condC2Pair_iff C .antisym .sym p q p q).mpr ⟨star c, fun i j => ?_⟩
    rw [← inner_conj_symm, hc j i]
    by_cases hij : i = j <;> [ (subst hij; simp); simp [hij, Ne.symm hij] ]
  · exact sdpi_condC2Pair_same_kind hC hsdpi hqf3 .antisym hpq hq

/-- Combined Theorems 6 and 8: an SDPI covariant code satisfying `(QF1)` and `(QF3)` satisfies
all of `(C2)`. -/
theorem sdpi_condC2 {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (hsdpi : IsSDPI C) (hqf1 : QF1 C) (hqf3 : QF3 C) : CondC2 C := by
  have hsp : IsSparse C := ((isSDPI_iff C).mp hsdpi).1
  rw [condC2_iff]; intro Γ Υ p q r s hpq hq hrs hs
  by_cases hpair : (p, q) = (r, s)
  · rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    exact sdpi_condC2Pair_eq_pair hC hsdpi hqf1 hqf3 Γ Υ hpq hq
  · exact sparse_condC2Pair_ne hC hsp Γ Υ hpq hq hrs hs hpair

/-- Counterexample refuting the literal statement of Theorem 8 (`ms.tex:430–436`) without `(QF1)`
at `d = 3`, `N = 10` (`u = (10, 0, 0)` with weight `11 / 13`, `v = (0, 5, 5)` with weight `2 / 13`).
All assumptions of literal Theorem 8 (`IsQuditCode`, `IsSDPI`, `QF3`) hold, while
`CondC2Pair C .sym .antisym 0 1 0 1` fails. -/
theorem literal_theorem8_counterexample :
    ∃ C : QuditSpace 3 →ₗᵢ[ℂ] symSpace 3 10,
      IsQuditCode C ∧ IsSDPI C ∧ QF3 C ∧ ¬ CondC2Pair C .sym .antisym 0 1 0 1 := by
  let u₀ : WeightVec 3 10 := ⟨fun ξ => if ξ = 0 then 10 else 0, by simp⟩
  let v₀ : WeightVec 3 10 := ⟨fun ξ => if ξ = 0 then 0 else 5, by decide⟩
  have hu₀_val : ∀ ξ : ZMod 3, u₀.1 ξ = if ξ = 0 then 10 else 0 := fun _ => rfl
  have hv₀_val : ∀ ξ : ZMod 3, v₀.1 ξ = if ξ = 0 then 0 else 5 := fun _ => rfl
  have hshift_u : ∀ δ ξ : ZMod 3, (shiftWeight u₀ δ).1 ξ = if ξ = δ then 10 else 0 := fun δ ξ => by
    simp only [shiftWeight_apply, hu₀_val, sub_eq_zero]
  have hshift_v : ∀ δ ξ : ZMod 3, (shiftWeight v₀ δ).1 ξ = if ξ = δ then 0 else 5 := fun δ ξ => by
    simp only [shiftWeight_apply, hv₀_val, sub_eq_zero]
  have huv_ne : u₀ ≠ v₀ := fun h => by
    have h0 := congrArg (fun w : WeightVec 3 10 => w.1 0) h; simp [u₀, v₀] at h0
  let S : Finset (WeightVec 3 10) := {u₀, v₀}
  let c : WeightVec 3 10 → ℂ := fun w =>
    if w = u₀ then (Real.sqrt (11 / 13 : ℝ) : ℂ)
    else if w = v₀ then (Real.sqrt (2 / 13 : ℝ) : ℂ) else 0
  have hnormSq_u : Complex.normSq (c u₀) = 11 / 13 := by
    simp only [c, ↓reduceIte, Complex.normSq_ofReal]; exact Real.mul_self_sqrt (by norm_num)
  have hnormSq_v : Complex.normSq (c v₀) = 2 / 13 := by
    simp only [c, huv_ne.symm, ↓reduceIte, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (by norm_num)
  have hnorm : ‖∑ w ∈ S, c w • symUnitVec w‖ = 1 := by
    rw [norm_sum_symUnitVec_eq_one_iff]; dsimp only [S]
    rw [Finset.sum_pair huv_ne, hnormSq_u, hnormSq_v]; norm_num
  have hu₀_W : u₀ ∈ Wset 3 10 := mem_Wset_iff.mpr
    ⟨mem_Vset_iff.mpr fun i j hi hj => by simp [u₀, hi, hj],
      mem_Uset_iff.mpr (by simp [u₀, weightedSum_def])⟩
  have hv₀_W : v₀ ∈ Wset 3 10 := mem_Wset_iff.mpr
    ⟨mem_Vset_iff.mpr fun i j hi hj => by simp [v₀, hi, hj],
      mem_Uset_iff.mpr (by rw [weightedSum_def]; decide)⟩
  have hZ : opZ 3 10 (∑ w ∈ S, c w • symUnitVec w) = ∑ w ∈ S, c w • symUnitVec w := by
    refine opZ_sum_symUnitVec_eq_self S c fun w hw => ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> [exact (mem_Wset_iff.mp hu₀_W).2; exact (mem_Wset_iff.mp hv₀_W).2]
  have hcop : Nat.Coprime 10 3 := by decide
  let C := mkCodeFromZero hcop (∑ w ∈ S, c w • symUnitVec w) hnorm hZ
  have hsum3 : ∀ f : ZMod 3 → ℕ, (∑ ξ : ZMod 3, f ξ) = f 0 + f 1 + f 2 := fun f => by
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  have hdist_S : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ∀ δ : ZMod 3,
      (w₁ ≠ w₂ ∨ δ ≠ 0) → 4 < l1Dist w₁ (shiftWeight w₂ δ) := by
    intro w₁ hw₁ w₂ hw₂ δ hcond
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;>
      rw [l1Dist_def, hsum3] <;> simp only [hu₀_val, hv₀_val, hshift_u, hshift_v]
    · have hδ : δ ≠ 0 := hcond.resolve_left (fun h => h rfl)
      fin_cases δ <;> [exact absurd rfl hδ; decide; decide]
    · fin_cases δ <;> decide
    · fin_cases δ <;> decide
    · have hδ : δ ≠ 0 := hcond.resolve_left (fun h => h rfl)
      fin_cases δ <;> [exact absurd rfl hδ; decide; decide]
  have hsp : IsSparse C := by
    rw [isSparse_iff]; refine ⟨fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ δ hcond => ?_⟩
    · rw [mem_symSupport_mkCodeFromZero_iff] at hw
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl <;>
        [exact (mem_Wset_iff.mp hu₀_W).2; exact (mem_Wset_iff.mp hv₀_W).2]
    · rw [mem_symSupport_mkCodeFromZero_iff] at hw₁ hw₂
      exact hdist_S w₁ hw₁.1 w₂ hw₂.1 δ hcond
  have h01Z : (0 : ZMod 3) ≠ 1 := by decide
  have hperm_S : ∀ σ : Equiv.Perm (ZMod 3), σ 0 = 0 →
      permWeight σ u₀ = u₀ ∧ permWeight σ v₀ = v₀ := fun σ hσ => by
    have hfix : ∀ (w : WeightVec 3 10), (∀ ξ ≠ 0, w.1 ξ = w.1 1) → permWeight σ w = w :=
      fun w hw => by
        ext ξ; rw [permWeight_apply]; by_cases hξ : ξ = 0
        · subst hξ; rw [hσ]
        · rw [hw (σ ξ) (fun h => hξ (σ.injective (h.trans hσ.symm))), hw ξ hξ]
    exact ⟨hfix u₀ fun ξ hξ => by simp [hu₀_val, hξ, h01Z.symm],
      hfix v₀ fun ξ hξ => by simp [hv₀_val, hξ, h01Z.symm]⟩
  have hdpe : IsDPI C := by
    rw [isDPI_iff]; refine ⟨fun w hw => ?_, fun w σ hσ => ?_⟩
    · rw [mem_symSupport_mkCodeFromZero_iff] at hw
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl <;> assumption
    · rw [mkCodeFromZero_apply_logicalKet, ZMod.val_zero, pow_zero, one_apply_eq_self,
        symBasis_repr_sum_symUnitVec, symBasis_repr_sum_symUnitVec]
      by_cases hw : w ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> [rw [(hperm_S σ hσ).1]; rw [(hperm_S σ hσ).2]]
      · have hpw : permWeight σ w ∉ S := fun hmem => hw (by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          have hσinv : σ⁻¹ 0 = 0 := by simpa using (congrArg σ.symm hσ).symm
          have hinvw : w = permWeight σ⁻¹ (permWeight σ w) := by
            rw [← permWeight_mul, mul_inv_cancel, permWeight_one]
          rcases hmem with heq | heq
          · left; rw [hinvw, heq, (hperm_S σ⁻¹ hσinv).1]
          · right; rw [hinvw, heq, (hperm_S σ⁻¹ hσinv).2])
        simp [hw, hpw]
  have hdist_distinct : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → 4 < l1Dist w₁ w₂ := fun w₁ hw₁ w₂ hw₂ hne =>
    by simpa [shiftWeight_zero] using hdist_S w₁ hw₁ w₂ hw₂ 0 (Or.inl hne)
  have heval : ∀ (Γ Υ : FlipKind) (k : ZMod 3),
      ⟪flipOp Γ (0 : ZMod 3) 1 (C (logicalKet k)),
        flipOp Υ (0 : ZMod 3) 1 (C (logicalKet k))⟫_ℂ =
        (11 / 13 : ℂ) * ⟪flipOp Γ (0 : ZMod 3) 1 (symUnitVec (shiftWeight u₀ k)),
          flipOp Υ (0 : ZMod 3) 1 (symUnitVec (shiftWeight u₀ k))⟫_ℂ +
        (2 / 13 : ℂ) * ⟪flipOp Γ (0 : ZMod 3) 1 (symUnitVec (shiftWeight v₀ k)),
          flipOp Υ (0 : ZMod 3) 1 (symUnitVec (shiftWeight v₀ k))⟫_ℂ := fun Γ Υ k => by
    rw [inner_flipOp_flipOp_mkCodeFromZero_sum_of_dist hcop S c hnorm hZ hdist_distinct Γ Υ
      h01Z h01Z k]
    dsimp only [S]; rw [Finset.sum_pair huv_ne, hnormSq_u, hnormSq_v]; push_cast; rfl
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hqf3 : QF3 C := by
    rw [qf3_iff]
    have hlhs := heval .sym .sym 0
    have hrhs := heval .sym .sym 2
    simp only [flipOp_sym, inner_opS_opS_symUnitVec_self h01Z, shiftWeight_zero, hu₀_val,
      hv₀_val, hshift_u, hshift_v, h01Z.symm, h02, h12, ↓reduceIte] at hlhs hrhs
    rw [show ((3 - 1 : ℕ) : ZMod 3) = 2 by decide, hlhs, hrhs]; norm_num
  have hnot : ¬ CondC2Pair C .sym .antisym 0 1 0 1 := by
    rw [condC2Pair_iff]; rintro ⟨cval, hcval⟩
    have h0 := heval .sym .antisym 0
    have h2 := heval .sym .antisym 2
    simp only [flipOp_sym, flipOp_antisym, inner_opS_opA_symUnitVec_self h01Z, shiftWeight_zero,
      hu₀_val, hv₀_val, hshift_u, hshift_v, h01Z.symm, h02, h12, ↓reduceIte] at h0 h2
    have hc0 : cval = (100 / 13 : ℂ) * Complex.I := by
      have h0eq : ⟪opS (0 : ZMod 3) 1 (C (logicalKet 0)),
          opA (0 : ZMod 3) 1 (C (logicalKet 0))⟫_ℂ = (100 / 13 : ℂ) * Complex.I := by
        rw [h0]; norm_num; ring
      simpa [flipOp_sym, flipOp_antisym, h0eq] using (hcval 0 0).symm
    have hc2 : cval = 0 := by
      have h2eq : ⟪opS (0 : ZMod 3) 1 (C (logicalKet 2)),
          opA (0 : ZMod 3) 1 (C (logicalKet 2))⟫_ℂ = 0 := by rw [h2]; norm_num
      simpa [flipOp_sym, flipOp_antisym, h2eq] using (hcval 2 2).symm
    exact Complex.I_ne_zero ((mul_eq_zero.mp (hc0.symm.trans hc2)).resolve_left (by norm_num))
  exact ⟨C, mkCodeFromZero_isQuditCode hcop _ hnorm hZ, (isSDPI_iff C).mpr ⟨hsp, hdpe⟩, hqf3, hnot⟩

/-! ### Section 2: Corollary 9 and `(QF1)` sign-change necessary condition -/

/-- Corollary 9 (`ms.tex:444–447`): for odd `d ≥ 3` and `N ≡ 1 (mod d)`, every SDPI covariant
code satisfying `(QF1)`, `(QF2)`, and `(QF3)` is a quantum error-correcting code (`IsQECC C`). -/
theorem sdpi_qecc_of_qf {d N : ℕ} [NeZero d] (hd : Odd d) (h3 : 3 ≤ d)
    (hN : (N : ZMod d) = 1) (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (hC : IsQuditCode C) (hsdpi : IsSDPI C) (hqf1 : QF1 C) (hqf2 : QF2 C)
    (hqf3 : QF3 C) : IsQECC C := by
  have hsp : IsSparse C := ((isSDPI_iff C).mp hsdpi).1
  have hdpe : IsDPI C := ((isSDPI_iff C).mp hsdpi).2
  obtain ⟨hC1, _, hC5⟩ := sparse_condC1_condC2_ne_condC5 hC hsp
  obtain ⟨hC3, hC4⟩ := dpi_condC3_condC4 h3 hC hdpe hqf1 hqf2
  exact reduced_kl_conditions hd hN C hC hC1 (sdpi_condC2 hC hsdpi hqf1 hqf3) hC3 hC4 hC5

/-- Necessary condition for `(QF1)` (`ms.tex:472–477`): if `N ≢ 0 (mod d)` and `C` is a DPI
covariant code satisfying `(QF1)`, then the support of `|0̄⟩` must contain both a vector `u` with
`u_0 < u_i` for some `i ≠ 0` and a vector `v` with `v_j < v_0` for some `j ≠ 0`. -/
theorem qf1_necessary_pos_neg {d N : ℕ} [NeZero d] (hN : (N : ZMod d) ≠ 0)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hdpe : IsDPI C)
    (hqf1 : QF1 C) :
    (∃ u ∈ symSupport (C (logicalKet 0)), ∃ i : ZMod d, i ≠ 0 ∧ u.1 0 < u.1 i) ∧
    (∃ v ∈ symSupport (C (logicalKet 0)), ∃ j : ZMod d, j ≠ 0 ∧ v.1 j < v.1 0) := by
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne d); omega
    subst hd1; exact hN (Subsingleton.elim (N : ZMod 1) 0)
  have hcoeff : ∀ u : WeightVec d N,
      ∑ i ∈ Finset.univ.erase (0 : ZMod d), ((u.1 i : ℝ) - (u.1 0 : ℝ)) =
        (N : ℝ) - (d : ℝ) * (u.1 0 : ℝ) := fun u => by
    have hsum_erase : ∑ i ∈ Finset.univ.erase (0 : ZMod d), (u.1 i : ℝ) = (N : ℝ) - u.1 0 := by
      have htot : (u.1 0 : ℝ) + ∑ i ∈ Finset.univ.erase (0 : ZMod d), (u.1 i : ℝ) = (N : ℝ) := by
        rw [Finset.add_sum_erase _ (fun i => (u.1 i : ℝ)) (Finset.mem_univ 0), ← Nat.cast_sum, u.2]
      linarith
    rw [Finset.sum_sub_distrib, hsum_erase, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  have hsum_zero : ∑ u : WeightVec d N, codeWeight C u * ((N : ℝ) - d * u.1 0) = 0 := by
    simp_rw [← hcoeff, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => dpi_qf1_moment_diff_eq_zero hC hdpe hqf1 i 0
  have hne_mul : ∀ u : WeightVec d N, (N : ℝ) - (d : ℝ) * (u.1 0 : ℝ) ≠ 0 := fun u heq => by
    have hnat : N = d * u.1 0 :=
      Nat.cast_injective (by push_cast; linarith : (N : ℝ) = ((d * u.1 0 : ℕ) : ℝ))
    apply hN; rw [hnat, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨u₀, hu₀⟩ : ∃ u : WeightVec d N, 0 < codeWeight C u := by
    by_contra hall; push Not at hall
    have h0 : ∑ u : WeightVec d N, codeWeight C u = 0 :=
      Finset.sum_eq_zero fun u _ => le_antisymm (hall u) (codeWeight_nonneg C u)
    linarith [sum_codeWeight_eq_one C]
  have hcontra : ∀ (s : ℝ),
      (∀ u ∈ symSupport (C (logicalKet 0)), 0 < s * ((N : ℝ) - d * u.1 0)) → False := fun s hp => by
    have hgt : 0 < ∑ u : WeightVec d N, codeWeight C u * (s * ((N : ℝ) - d * u.1 0)) := by
      refine Finset.sum_pos' (fun u _ => ?_)
        ⟨u₀, Finset.mem_univ u₀, mul_pos hu₀ (hp u₀ ((codeWeight_pos_iff C u₀).mp hu₀))⟩
      by_cases hu : u ∈ symSupport (C (logicalKet 0))
      · exact mul_nonneg (codeWeight_nonneg C u) (le_of_lt (hp u hu))
      · simp [le_antisymm (not_lt.mp ((codeWeight_pos_iff C u).not.mpr hu)) (codeWeight_nonneg C u)]
    have h0 : ∑ u : WeightVec d N, codeWeight C u * (s * ((N : ℝ) - d * u.1 0)) = 0 := by
      simp_rw [show ∀ u : WeightVec d N, codeWeight C u * (s * ((N : ℝ) - d * u.1 0)) =
        s * (codeWeight C u * ((N : ℝ) - d * u.1 0)) from fun _ => by ring,
        ← Finset.mul_sum, hsum_zero, mul_zero]
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hno; push Not at hno
    refine hcontra (-1) fun u hu => ?_
    have hle : ∑ i ∈ Finset.univ.erase (0 : ZMod d), ((u.1 i : ℝ) - (u.1 0 : ℝ)) ≤ 0 :=
      Finset.sum_nonpos fun i hi => by
        have := Nat.cast_le (α := ℝ).mpr (hno u hu i (Finset.mem_erase.mp hi).1); linarith
    rw [hcoeff u] at hle; linarith [lt_of_le_of_ne hle (hne_mul u)]
  · by_contra hno; push Not at hno
    refine hcontra 1 fun u hu => ?_
    have hge : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod d), ((u.1 j : ℝ) - (u.1 0 : ℝ)) :=
      Finset.sum_nonneg fun j hj => by
        have := Nat.cast_le (α := ℝ).mpr (hno u hu j (Finset.mem_erase.mp hj).1); linarith
    rw [hcoeff u] at hge; linarith [lt_of_le_of_ne hge (hne_mul u).symm]

/-! ### Section 3: Section V.C generalizations for arbitrary `η ∈ (ZMod d)ˣ` -/

/-- Under the Section V.C embedding `N ≡ η (mod d)` with `η ∈ (ZMod d)ˣ`, logical codewords
satisfy `Z̄_d |k̄⟩ = ζ_d^{kη} |k̄⟩` (`ms.tex:538–543`). -/
theorem opZ_codeWord_of_unit {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (η : (ZMod d)ˣ) (hN : (N : ZMod d) = η.1) (k : ZMod d) :
    opZ d N (C (logicalKet k)) = WeylHeisenberg.rootOfUnity (k * η.1) • C (logicalKet k) := by
  rw [opZ_codeWord hC k, hN, mul_comm]

private theorem opZ_opD_codeWord {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (r k : ZMod d) :
    opZ d N (opD r (C (logicalKet k))) =
      WeylHeisenberg.rootOfUnity ((N : ZMod d) * k) • opD r (C (logicalKet k)) := by
  rw [opD_opZ_comm, opZ_codeWord hC k, map_smul]

private theorem inner_flipOp_eq_zero_of_opZ_eig_gen {d N : ℕ} [NeZero d]
    {ψ φ : symSpace d N} {k p q : ZMod d} (Γ : FlipKind)
    (hψ : opZ d N ψ = WeylHeisenberg.rootOfUnity k • ψ)
    (hφ : opZ d N φ = WeylHeisenberg.rootOfUnity k • φ) (hpq : p ≠ q) :
    ⟪ψ, flipOp Γ p q φ⟫_ℂ = 0 := by
  have hsum : φ = ∑ u : WeightVec d N, (symBasis d N).repr φ u • symBasisVec u := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr φ).symm
  rw [hsum, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : (symBasis d N).repr φ u = 0
  · simp [hu]
  · have hwu : weightedSum u = k :=
      mem_Uset_iff.mp (symSupport_subset_Uset_of_opZ_eig hφ (mem_symSupport_iff.mpr hu))
    rw [map_smul, inner_smul_right]
    have hstep : ∀ {a b : ZMod d} (hab : a ≠ b) (hb : 0 < u.1 b),
        ⟪ψ, symBasisVec (stepWeight u a b hab hb)⟫_ℂ = 0 := fun hab hb => by
      refine opZ_eigenspace_orthogonal hψ (opZ_symBasisVec _) ?_
      rw [weightedSum_stepWeight, hwu]
      exact fun h => hab (sub_eq_zero.mp (by linear_combination -h))
    have hite : ∀ (P : Prop) [Decidable P] (c : P → ℂ) (v : P → symSpace d N),
        (∀ h, ⟪ψ, v h⟫_ℂ = 0) → ⟪ψ, if h : P then c h • v h else 0⟫_ℂ = 0 := fun P _ c v hv => by
      split_ifs with h <;> [ (rw [inner_smul_right, hv h, mul_zero]); exact inner_zero_right ψ ]
    suffices h0 : ⟪ψ, flipOp Γ p q (symBasisVec u)⟫_ℂ = 0 by simp [h0]
    cases Γ
    · rw [flipOp_sym, opS_symBasisVec hpq, inner_add_right,
        hite _ _ _ (hstep hpq), hite _ _ _ (hstep hpq.symm), add_zero]
    · rw [flipOp_antisym, opA_symBasisVec hpq, inner_add_right,
        hite _ _ _ (hstep hpq), hite _ _ _ (hstep hpq.symm), add_zero]

private theorem kl1_of_condC1_gen {d N : ℕ} [NeZero d] (hd : Odd d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC1 : CondC1 C)
    {p q : ℕ} (hpq : p < q) (hq : q < d) (i j : ZMod d) :
    ⟪C (logicalKet i), opS (p : ZMod d) (q : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  by_cases hij : i = j
  · subst hij
    simpa [flipOp_sym] using inner_flipOp_eq_zero_of_opZ_eig_gen .sym
      (opZ_codeWord hC i) (opZ_codeWord hC i) (zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq hpq.ne)
  · by_cases hle : q - p ≤ (d - 1) / 2
    · have hshift := inner_opS_shift hC (i - (p : ZMod d)) (j - (p : ZMod d))
        (p : ZMod d) (q : ZMod d) (p : ZMod d)
      simp only [sub_add_cancel, sub_self] at hshift
      rw [hshift, ← Nat.cast_sub (le_of_lt hpq)]
      exact (condC1_iff C).mp hC1 (i - (p : ZMod d)) (j - (p : ZMod d))
        (fun h => hij (sub_left_inj.mp h)) (q - p) (by omega) hle
    · have hshift := inner_opS_shift hC (i - (q : ZMod d)) (j - (q : ZMod d))
        (p : ZMod d) (q : ZMod d) (q : ZMod d)
      simp only [sub_add_cancel, sub_self] at hshift
      rw [hshift, opS_comm,
        show (p : ZMod d) - (q : ZMod d) = ((d + p - q : ℕ) : ZMod d) by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]]
      rcases hd with ⟨m, hdm⟩
      exact (condC1_iff C).mp hC1 (i - (q : ZMod d)) (j - (q : ZMod d))
        (fun h => hij (sub_left_inj.mp h)) (d + p - q) (by omega) (by omega)

private theorem kl2_of_kl1_gen {d N : ℕ} [NeZero d] (hd : Odd d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC1 : CondC1 C)
    {p q : ℕ} (hpq : p < q) (hq : q < d) (i j : ZMod d) :
    ⟪C (logicalKet i), opA (p : ZMod d) (q : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  have hS := kl1_of_condC1_gen hd hC hC1 hpq hq i j
  have hconj := congrArg
    (fun T : symSpace d N →ₗ[ℂ] symSpace d N => ⟪C (logicalKet i), T (C (logicalKet j))⟫_ℂ)
    (hw_sym_opZ_opS (d := d) (N := N) (p : ZMod d) (q : ZMod d))
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right] at hconj
  have hlhs : ⟪C (logicalKet i), symRepOp (Matrix.quditPhase d)ᴴ
      (opS (p : ZMod d) (q : ZMod d) (opZ d N (C (logicalKet j))))⟫_ℂ = 0 := by
    rw [← inner_symRepOp_left, ← opZ_def, opZ_codeWord hC i, opZ_codeWord hC j, map_smul,
      inner_smul_left, inner_smul_right, hS, mul_zero, mul_zero]
  rw [hlhs, hS, mul_zero, zero_sub] at hconj
  have him_ne : ((WeylHeisenberg.rootOfUnity ((q : ZMod d) - (p : ZMod d))).im : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr fun him => ?_
    have hstar : star (WeylHeisenberg.rootOfUnity ((q : ZMod d) - (p : ZMod d))) =
        WeylHeisenberg.rootOfUnity ((q : ZMod d) - (p : ZMod d)) := by
      apply Complex.ext <;> simp [him]
    rw [WeylHeisenberg.rootOfUnity_star] at hstar
    have h2a : ((q : ZMod d) - (p : ZMod d)) * 2 = 0 := by
      have hneg := WeylHeisenberg.rootOfUnity_injective hstar
      have : ((q : ZMod d) - (p : ZMod d)) + ((q : ZMod d) - (p : ZMod d)) = 0 := by
        nth_rw 1 [← hneg]; exact neg_add_cancel _
      simpa [mul_two] using this
    have hunit2 : IsUnit (2 : ZMod d) :=
      (ZMod.isUnit_iff_coprime 2 d).mpr (Nat.coprime_two_left.mpr hd)
    exact (sub_ne_zero.mpr (zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq hpq.ne).symm)
      (hunit2.mul_left_eq_zero.mp h2a)
  exact (mul_eq_zero.mp (neg_eq_zero.mp hconj.symm)).resolve_left him_ne

private theorem kl3_of_condC3_of_coprime {d N : ℕ} [NeZero d] (hcop : Nat.Coprime N d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC3 : CondC3 C) (l : ℕ) :
    ∃ c : ℂ, ∀ i j : ZMod d,
      ⟪C (logicalKet i), opD (l : ZMod d) (C (logicalKet j))⟫_ℂ =
        c * (if i = j then 1 else 0) := by
  obtain ⟨c, hc⟩ := (condC3_iff C).mp hC3
  have hunit : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcop
  refine ⟨c, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]
    let m : ZMod d := ((d - 2 : ℕ) : ZMod d) - (l : ZMod d)
    have hshift := inner_opD_shift hC i i ((d - 2 : ℕ) : ZMod d) m
    rw [show ((d - 2 : ℕ) : ZMod d) - m = (l : ZMod d) by simp [m]] at hshift
    rw [← hshift]; exact hc (i + m)
  · simp only [hij, ↓reduceIte, mul_zero]
    exact opZ_eigenspace_orthogonal (opZ_codeWord hC i) (opZ_opD_codeWord hC (l : ZMod d) j)
      (fun h => hij (hunit.mul_left_cancel h))

private theorem kl5_of_condC5_gen {d N : ℕ} [NeZero d] {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N}
    (hC : IsQuditCode C) (hC5 : CondC5 C) (Γ : FlipKind) {p q l : ℕ} (hpq : p < q) (hq : q < d)
    (hl : l + 1 < d) (i j : ZMod d) :
    ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
      opD (l : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  by_cases hij : i = j
  · subst hij
    have hleft : ∀ ψ φ : symSpace d N, ⟪flipOp Γ (p : ZMod d) (q : ZMod d) ψ, φ⟫_ℂ =
        ⟪ψ, flipOp Γ (p : ZMod d) (q : ZMod d) φ⟫_ℂ := fun ψ φ => by
      cases Γ <;> [ (simp only [flipOp_sym]; exact inner_opS_left _ _ ψ φ);
        (simp only [flipOp_antisym]; exact inner_opA_left _ _ ψ φ) ]
    rw [hleft]
    exact inner_flipOp_eq_zero_of_opZ_eig_gen Γ (opZ_codeWord hC i)
      (opZ_opD_codeWord hC (l : ZMod d) i) (zmod_cast_ne_of_ne_lt (lt_trans hpq hq) hq hpq.ne)
  · exact (condC5_iff C).mp hC5 Γ p q l hpq hq hl i j hij

private theorem kl7_of_condC4_of_coprime {d N : ℕ} [NeZero d] (hcop : Nat.Coprime N d)
    {C : QuditSpace d →ₗᵢ[ℂ] symSpace d N} (hC : IsQuditCode C) (hC4 : CondC4 C)
    {p q : ℕ} (hp : p + 1 < d) (hq : q + 1 < d) :
    ∃ c : ℂ, ∀ i j : ZMod d,
      ⟪opD (p : ZMod d) (C (logicalKet i)), opD (q : ZMod d) (C (logicalKet j))⟫_ℂ =
        c * (if i = j then 1 else 0) := by
  have hle : ∀ {a b : ℕ}, a ≤ b → b + 1 < d → ∃ c : ℂ, ∀ i j : ZMod d,
      ⟪opD (a : ZMod d) (C (logicalKet i)), opD (b : ZMod d) (C (logicalKet j))⟫_ℂ =
        c * (if i = j then 1 else 0) := fun {a b} hab hb => by
    obtain ⟨c, hc⟩ := (condC4_iff C).mp hC4 (d - 2 - b + a) (by omega)
    have hunit : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).mpr hcop
    refine ⟨c, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]
      let m : ZMod d := ((d - 2 - b : ℕ) : ZMod d)
      have hshift := inner_opD_opD_shift hC i i ((d - 2 - b + a : ℕ) : ZMod d)
        ((d - 2 : ℕ) : ZMod d) m
      rw [show ((d - 2 - b + a : ℕ) : ZMod d) - m = (a : ZMod d) by simp [m, Nat.cast_add],
        show ((d - 2 : ℕ) : ZMod d) - m = (b : ZMod d) by
          simp [m, Nat.cast_sub (by omega : b ≤ d - 2)]] at hshift
      rw [← hshift]; exact hc (i + m)
    · simp only [hij, ↓reduceIte, mul_zero]
      exact opZ_eigenspace_orthogonal (opZ_opD_codeWord hC _ i) (opZ_opD_codeWord hC _ j)
        (fun h => hij (hunit.mul_left_cancel h))
  rcases le_total p q with hpq | hqp
  · exact hle hpq hq
  · obtain ⟨c, hc⟩ := hle hqp hp
    refine ⟨star c, fun i j => ?_⟩
    rw [← inner_conj_symm, hc j i]
    by_cases hij : i = j <;> [ (subst hij; simp); simp [hij, Ne.symm hij] ]

/-- Repaired Theorem 5 generalized to arbitrary coprime `Nat.Coprime N d` (`ms.tex:536–544`):
for odd `d` and `Nat.Coprime N d`, conditions `(C1)`–`(C5)` imply `IsQECC C`. -/
theorem reduced_kl_conditions_of_coprime {d N : ℕ} [NeZero d] (hd : Odd d)
    (hcop : Nat.Coprime N d) (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (hC : IsQuditCode C) (hC1 : CondC1 C) (hC2 : CondC2 C) (hC3 : CondC3 C)
    (hC4 : CondC4 C) (hC5 : CondC5 C) : IsQECC C := by
  have hC2' : ∀ (Γ Υ : FlipKind) {p q r s : ℕ}, p < q → q < d → r < s → s < d →
      ∃ c : ℂ, ∀ i j : ZMod d,
        ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
          flipOp Υ (r : ZMod d) (s : ZMod d) (C (logicalKet j))⟫_ℂ =
          c * (if i = j then 1 else 0) := fun Γ Υ {_ _ _ _} hpq hq hrs hs => by
    obtain ⟨c, hc⟩ := (condC2Pair_iff C Γ Υ _ _ _ _).mp
      ((condC2_iff C).mp hC2 Γ Υ _ _ _ _ hpq hq hrs hs)
    exact ⟨c, fun i j => by rw [hc i j]; split_ifs <;> simp⟩
  rw [isQECC_iff]; intro E₁ hE₁ E₂ hE₂; rw [mem_errorBasis_iff] at hE₁ hE₂
  rcases hE₁ with rfl | ⟨p, q, hpq, hq, rfl⟩ | ⟨p, q, hpq, hq, rfl⟩ | ⟨l₁, hl₁, rfl⟩
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, _, rfl⟩
    · exact ⟨1, fun i j => by simp [C.inner_map_map]⟩
    · exact ⟨0, fun i j => by simpa using kl1_of_condC1_gen hd hC hC1 hrs hs i j⟩
    · exact ⟨0, fun i j => by simpa using kl2_of_kl1_gen hd hC hC1 hrs hs i j⟩
    · simpa using kl3_of_condC3_of_coprime hcop hC hC3 l₂
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · exact ⟨0, fun i j => by
        rw [LinearMap.id_apply, inner_opS_left]; simpa using kl1_of_condC1_gen hd hC hC1 hpq hq i j⟩
    · simpa [flipOp_sym] using hC2' .sym .sym hpq hq hrs hs
    · simpa [flipOp_sym, flipOp_antisym] using hC2' .sym .antisym hpq hq hrs hs
    · exact ⟨0, fun i j => by simpa [flipOp_sym] using kl5_of_condC5_gen hC hC5 .sym hpq hq hl₂ i j⟩
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · exact ⟨0, fun i j => by
        rw [LinearMap.id_apply, inner_opA_left]; simpa using kl2_of_kl1_gen hd hC hC1 hpq hq i j⟩
    · simpa [flipOp_sym, flipOp_antisym] using hC2' .antisym .sym hpq hq hrs hs
    · simpa [flipOp_antisym] using hC2' .antisym .antisym hpq hq hrs hs
    · exact ⟨0, fun i j => by
        simpa [flipOp_antisym] using kl5_of_condC5_gen hC hC5 .antisym hpq hq hl₂ i j⟩
  · rcases hE₂ with rfl | ⟨r, s, hrs, hs, rfl⟩ | ⟨r, s, hrs, hs, rfl⟩ | ⟨l₂, hl₂, rfl⟩
    · obtain ⟨c, hc⟩ := kl3_of_condC3_of_coprime hcop hC hC3 l₁
      exact ⟨c, fun i j => by rw [LinearMap.id_apply, inner_opD_left]; exact hc i j⟩
    · exact ⟨0, fun i j => by
        have h0 := kl5_of_condC5_gen hC hC5 .sym hrs hs hl₁ j i
        simp only [flipOp_sym] at h0; rw [← inner_conj_symm, h0]; simp⟩
    · exact ⟨0, fun i j => by
        have h0 := kl5_of_condC5_gen hC hC5 .antisym hrs hs hl₁ j i
        simp only [flipOp_antisym] at h0; rw [← inner_conj_symm, h0]; simp⟩
    · exact kl7_of_condC4_of_coprime hcop hC hC4 hl₁ hl₂

/-- Repaired Theorem 5 for any unit congruence `N ≡ η (mod d)` (`η ∈ (ZMod d)ˣ`,
`ms.tex:536–544`). -/
theorem reduced_kl_conditions_of_unit {d N : ℕ} [NeZero d] (hd : Odd d)
    (η : (ZMod d)ˣ) (hN : (N : ZMod d) = η.1) (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (hC : IsQuditCode C) (hC1 : CondC1 C) (hC2 : CondC2 C) (hC3 : CondC3 C)
    (hC4 : CondC4 C) (hC5 : CondC5 C) : IsQECC C :=
  reduced_kl_conditions_of_coprime hd
    ((ZMod.isUnit_iff_coprime N d).mp (by rw [hN]; exact η.isUnit)) C hC hC1 hC2 hC3 hC4 hC5

/-- Corollary 9 generalized to arbitrary coprime `Nat.Coprime N d` (`ms.tex:536–544`): for odd
`d ≥ 3` and `Nat.Coprime N d`, every SDPI covariant code satisfying `(QF1)`, `(QF2)`, and `(QF3)`
is a quantum error-correcting code (`IsQECC C`). -/
theorem sdpi_qecc_of_qf_of_coprime {d N : ℕ} [NeZero d] (hd : Odd d) (h3 : 3 ≤ d)
    (hcop : Nat.Coprime N d) (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (hC : IsQuditCode C) (hsdpi : IsSDPI C) (hqf1 : QF1 C) (hqf2 : QF2 C)
    (hqf3 : QF3 C) : IsQECC C := by
  have hsp : IsSparse C := ((isSDPI_iff C).mp hsdpi).1
  have hdpe : IsDPI C := ((isSDPI_iff C).mp hsdpi).2
  obtain ⟨hC1, _, hC5⟩ := sparse_condC1_condC2_ne_condC5 hC hsp
  obtain ⟨hC3, hC4⟩ := dpi_condC3_condC4 h3 hC hdpe hqf1 hqf2
  exact reduced_kl_conditions_of_coprime hd hcop C hC hC1 (sdpi_condC2 hC hsdpi hqf1 hqf3)
    hC3 hC4 hC5

/-- Corollary 9 for any unit congruence `N ≡ η (mod d)` (`η ∈ (ZMod d)ˣ`, `ms.tex:536–544`). -/
theorem sdpi_qecc_of_qf_of_unit {d N : ℕ} [NeZero d] (hd : Odd d) (h3 : 3 ≤ d)
    (η : (ZMod d)ˣ) (hN : (N : ZMod d) = η.1) (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (hC : IsQuditCode C) (hsdpi : IsSDPI C) (hqf1 : QF1 C) (hqf2 : QF2 C)
    (hqf3 : QF3 C) : IsQECC C :=
  sdpi_qecc_of_qf_of_coprime hd h3
    ((ZMod.isUnit_iff_coprime N d).mp (by rw [hN]; exact η.isUnit)) C hC hsdpi hqf1 hqf2 hqf3

end Papers.arxiv_2410_02407
