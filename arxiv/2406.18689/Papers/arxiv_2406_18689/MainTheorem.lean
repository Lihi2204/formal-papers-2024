module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlene Kalle, Fanni M. Sélley, Jörg M.
   Thuswaldner, "A finiteness condition for complex continued fraction algorithms",
   arXiv:2406.18689v2, https://arxiv.org/abs/2406.18689, DOI: https://doi.org/10.1090/proc/17380.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18689.BoundaryRecurrence

import Papers.arxiv_2406_18689.RadiusBound

/-!
# Uniform Coefficient Bounds and Main Finiteness Theorem

Formalization of the proof of Theorem 3.1 of C. Kalle, F. M. Sélley, and
J. M. Thuswaldner, *A finiteness condition for complex continued fraction algorithms*
(`arXiv:2406.18689v2`):

1. **Uniform coefficient bounds across $\mathcal{D} \cap \mathbb{Q}^2$**:
   `exists_orbitCoeff_bound_of_rat_mem_admissibleSet`, bounding $|A_{n-1}|$, $|A_n|$, and
   $\|B_n\|$ uniformly across every valid orbit chain $(G_0, \dots, G_N)$ for
   $\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D} \cap \mathbb{Q}^2$, covering both the
   strictly admissible interior $\mathcal{D}^\circ$ (via Lemma 4.4) and the
   unit-circle tangency boundary $\mathcal{D} \setminus \mathcal{D}^\circ$ (via rational grid
   separation and Corner Exclusion).
2. **Finiteness of the boundary generalized-circle cover**:
   `exists_finset_genCircle_cover_orbitFrontier`.
3. **Theorem 3.1**:
   `exists_isFinitePartition_of_rat_mem_admissibleSet` and
   `satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet`.

## Main declarations

- `Papers.arxiv_2406_18689.exists_orbitCoeff_bound_of_rat_mem_admissibleSet`,
  `Papers.arxiv_2406_18689.exists_finset_genCircle_cover_orbitFrontier`.
- `Papers.arxiv_2406_18689.exists_isFinitePartition_of_rat_mem_admissibleSet`,
  `Papers.arxiv_2406_18689.satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet`.

## Source correspondence

- `alphahurwitz_markov_arxiv_20241210.tex` (`arXiv:2406.18689v2`), Section 3 & Section 4:
  - Theorem 3.1: `exists_isFinitePartition_of_rat_mem_admissibleSet`,
    `satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 3.1 and Section 4).
-/

public section

namespace Papers.arxiv_2406_18689

open AlphaHurwitzContFract Complex MeasureTheory Set

private def IsRatGridPoint (q s : ℕ) (z : ℂ) : Prop :=
  ∃ (u v : ℤ), z.re = (u : ℝ) / q ∧ z.im = (v : ℝ) / s

private lemma isRatGridPoint_star_sub {q s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    {v : ℂ} (hv : IsRatGridPoint q s v) (b : GaussianInt) :
    IsRatGridPoint q s (star v - (b : ℂ)) := by
  obtain ⟨u, w, hu, hw⟩ := hv
  refine ⟨u - b.re * (q : ℤ), -w - b.im * (s : ℤ), ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.star_def, Complex.conj_re, hu, GaussianInt.intCast_re,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hq]
  · simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, hw, GaussianInt.intCast_im,
      Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hs]

private lemma finite_isRatGridPoint_norm_le {q s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0) (R : ℝ) :
    {z : ℂ | IsRatGridPoint q s z ∧ ‖z‖ ≤ R}.Finite := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  let Nq : ℤ := ⌈R * (q : ℝ)⌉ + 1
  let Ns : ℤ := ⌈R * (s : ℝ)⌉ + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-Nq) Nq ×ˢ Finset.Icc (-Ns) Ns
  refine (box.finite_toSet.image (fun p : ℤ × ℤ ↦
    (⟨(p.1 : ℝ) / q, (p.2 : ℝ) / s⟩ : ℂ))).subset ?_
  rintro z ⟨⟨u, v, hu, hv⟩, hzR⟩
  have hre_abs : |z.re| ≤ R := le_trans (Complex.abs_re_le_norm z) hzR
  have him_abs : |z.im| ≤ R := le_trans (Complex.abs_im_le_norm z) hzR
  have hu_le : |(u : ℝ)| ≤ R * (q : ℝ) := by
    rw [hu, abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos] at hre_abs; exact hre_abs
  have hv_le : |(v : ℝ)| ≤ R * (s : ℝ) := by
    rw [hv, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos] at him_abs; exact him_abs
  have hu1 : (u : ℝ) ≤ (Nq : ℝ) := by
    have := Int.le_ceil (R * (q : ℝ)); dsimp [Nq]; push_cast; linarith [(abs_le.mp hu_le).2]
  have hu2 : ((-Nq : ℤ) : ℝ) ≤ (u : ℝ) := by
    have := Int.le_ceil (R * (q : ℝ)); dsimp [Nq]; push_cast; linarith [(abs_le.mp hu_le).1]
  have hv1 : (v : ℝ) ≤ (Ns : ℝ) := by
    have := Int.le_ceil (R * (s : ℝ)); dsimp [Ns]; push_cast; linarith [(abs_le.mp hv_le).2]
  have hv2 : ((-Ns : ℤ) : ℝ) ≤ (v : ℝ) := by
    have := Int.le_ceil (R * (s : ℝ)); dsimp [Ns]; push_cast; linarith [(abs_le.mp hv_le).1]
  refine ⟨(u, v), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨Int.cast_le.mp hu2, Int.cast_le.mp hu1⟩, Finset.mem_Icc.mpr
    ⟨Int.cast_le.mp hv2, Int.cast_le.mp hv1⟩⟩), ?_⟩
  exact Complex.ext hu.symm hv.symm

private lemma exists_positive_min_on_finset {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) :
    ∃ δ > 0, ∀ x ∈ S, δ ≤ f x := by
  by_cases hS : S.Nonempty
  · refine ⟨S.inf' hS f, (Finset.lt_inf'_iff hS).mpr hf, fun x hx ↦ Finset.inf'_le f hx⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨1, zero_lt_one, by simp⟩

private lemma exists_dist_pos_from_compact {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    {w : ℂ} (hw : w ∉ K) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ ‖w - x‖ := by
  have hcomp : IsCompact ((fun x : ℂ ↦ ‖w - x‖) '' K) :=
    hK.image (continuous_const.sub continuous_id).norm
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hd_min⟩ := hcomp.exists_isLeast (hKne.image _)
  have hne : w ≠ x₀ := fun h ↦ hw (h ▸ hx₀)
  refine ⟨‖w - x₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne), fun x hx ↦ ?_⟩
  exact hd_min ⟨x, hx, rfl⟩

private lemma exists_bounded_initial_params {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    {G₀ : Set ℂ} (hG₀ : G₀ ∈ initialBoundaryCircles p q r s) :
    ∃ (A₀ : ℤ) (B₀ : GaussianInt),
      B₀ ≠ 0 ∧ B₀.norm ≤ (q : ℤ) ^ 2 + (s : ℤ) ^ 2 ∧
        G₀ = genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ)) := by
  rw [initialBoundaryCircles_def] at hG₀
  simp only [Finset.mem_insert, Finset.mem_singleton] at hG₀
  rcases hG₀ with rfl | rfl | rfl | rfl
  · refine ⟨(r : ℤ) - s, ⟨0, (s : ℤ)⟩, ?_, ?_, ?_⟩
    · intro h0; exact hs (by have := congrArg Zsqrtd.im h0; simp at this; omega)
    · simp [Zsqrtd.norm_def]; nlinarith
    · congr 1
      · simp [GaussianInt.toComplex_def]
      · push_cast; ring
  · refine ⟨(r : ℤ), ⟨0, (s : ℤ)⟩, ?_, ?_, ?_⟩
    · intro h0; exact hs (by have := congrArg Zsqrtd.im h0; simp at this; omega)
    · simp [Zsqrtd.norm_def]; nlinarith
    · congr 1
      simp [GaussianInt.toComplex_def]
  · refine ⟨(p : ℤ) - q, ⟨(q : ℤ), 0⟩, ?_, ?_, ?_⟩
    · intro h0; exact hq (by have := congrArg Zsqrtd.re h0; simp at this; omega)
    · simp [Zsqrtd.norm_def]; nlinarith
    · congr 1
      · simp [GaussianInt.toComplex_def]
      · push_cast; ring
  · refine ⟨(p : ℤ), ⟨(q : ℤ), 0⟩, ?_, ?_, ?_⟩
    · intro h0; exact hq (by have := congrArg Zsqrtd.re h0; simp at this; omega)
    · simp [Zsqrtd.norm_def]; nlinarith
    · congr 1
      simp [GaussianInt.toComplex_def]

private lemma genCircleM_zero_infinite {A₀ : ℤ} {B₀ : GaussianInt} (hB₀ : B₀ ≠ 0) :
    (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))).Infinite := by
  have hB0_ne : (B₀ : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hB₀
  let z₀ : ℂ := (((2 * (A₀ : ℝ)) / (2 * ‖(B₀ : ℂ)‖ ^ 2)) : ℝ) • (B₀ : ℂ)
  let d : ℂ := Complex.I * (B₀ : ℂ)
  have hd_ne : d ≠ 0 := mul_ne_zero Complex.I_ne_zero hB0_ne
  refine Set.infinite_range_of_injective (f := fun t : ℝ ↦ z₀ + t • d) ?_ |>.mono ?_
  · intro t₁ t₂ heq
    have hsub : (t₁ - t₂) • d = 0 := by
      have := congrArg (· - z₀) heq
      simp only [add_sub_cancel_left] at this
      rw [sub_smul, this, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hd_ne)
  · rintro _ ⟨t, rfl⟩
    rw [genCircleM_def, Complex.mem_genCircle_zero_iff, mul_add, Complex.add_re]
    have h1 : (star (B₀ : ℂ) * z₀).re = (2 * (A₀ : ℝ)) / 2 := by
      dsimp [z₀]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ (B₀ : ℂ)), mul_assoc,
        Complex.re_ofReal_mul, mul_comm (starRingEnd ℂ (B₀ : ℂ)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hb2 : ‖(B₀ : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hB0_ne)
      field_simp [hb2]
    have h2 : (star (B₀ : ℂ) * (t • d)).re = 0 := by
      dsimp [d]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ (B₀ : ℂ)), mul_assoc,
        Complex.re_ofReal_mul]
      have hre : (star (B₀ : ℂ) * (Complex.I * (B₀ : ℂ))).re = 0 := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_mul_re,
          Complex.I_mul_im]
        ring
      rw [Complex.star_def] at hre
      rw [hre, mul_zero]
    rw [h1, h2, add_zero]

private lemma orbitSetSeq_sdiff_zero_ne {A₀ : ℤ} {B₀ : GaussianInt} (hB₀ : B₀ ≠ 0)
    (zs : ℕ → GaussianInt) (n : ℕ) :
    (orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs n \ {0}).Nonempty := by
  have hinf : (orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs n).Infinite := by
    induction n with
    | zero =>
      simpa only [orbitSetSeq_zero] using genCircleM_zero_infinite (A₀ := A₀) hB₀
    | succ k ihk =>
      rw [orbitSetSeq_succ]
      refine ((ihk.sdiff (Set.finite_singleton 0)).image ?_).image ?_
      · intro _ _ _ _ hxy; exact inv_injective hxy
      · intro _ _ _ _ hxy; exact sub_left_injective hxy
  obtain ⟨v, hvG, hv0⟩ := (hinf.sdiff (Set.finite_singleton 0)).nonempty
  exact ⟨v, hvG, hv0⟩

private lemma orbitSetSeq_update_eq {G₀ : Set ℂ} {zs : ℕ → GaussianInt} {z : GaussianInt} :
    ∀ (m k : ℕ), m ≤ k → orbitSetSeq G₀ (Function.update zs k z) m = orbitSetSeq G₀ zs m
  | 0, _, _ => rfl
  | m + 1, k, hk => by
    simp only [orbitSetSeq_succ, Function.update_of_ne (by omega : m ≠ k)]
    rw [orbitSetSeq_update_eq (m := m) (k := k) (by omega)]

private lemma exists_one_step_extension {α : ℝ × ℝ} {A₀ : ℤ} {B₀ : GaussianInt}
    (hB₀ : B₀ ≠ 0) (zs : ℕ → GaussianInt) (k : ℕ) :
    ∃ z : GaussianInt,
      (orbitSetSeq (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ)))
        (Function.update zs k z) (k + 1) ∩ alphaSquare α).Nonempty := by
  obtain ⟨u, huG, hu0⟩ := orbitSetSeq_sdiff_zero_ne hB₀ zs k
  refine ⟨round α u⁻¹, ?_⟩
  rw [orbitSetSeq_succ, orbitSetSeq_update_eq k k le_rfl, Function.update_self]
  exact ⟨u⁻¹ - (round α u⁻¹ : ℂ), ⟨u⁻¹, ⟨u, ⟨huG, hu0⟩, rfl⟩, rfl⟩, sub_round_mem_square α u⁻¹⟩

/-- Rational grid separation parameters for $\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D}
\cap \mathbb{Q}^2$ in the boundary case $\rho_{\min}(\boldsymbol{\alpha}) = 0$. -/
private structure BoundaryGridParams (p q r s : ℕ) where
  E_fin : Finset ℂ
  G2_fin : Finset ℂ
  Z3_fin : Finset GaussianInt
  Cand_fin : Finset ℂ
  hE_mem : ∀ v : ℂ, v ∈ E_fin ↔ v ∈ closure (alphaSquare ((p : ℝ) / q, (r : ℝ) / s)) ∧ ‖v‖ = 1
  hE_grid : ∀ v ∈ E_fin, IsRatGridPoint q s v
  hG2_mem : ∀ w : ℂ, IsRatGridPoint q s w → ‖w‖ ≤ 2 → w ∈ G2_fin
  hZ3_mem : ∀ z : GaussianInt, ‖(z : ℂ)‖ ≤ 3 → z ∈ Z3_fin
  hCand_mem : ∀ v ∈ E_fin, ∀ z ∈ Z3_fin, (v + (z : ℂ))⁻¹ ∈ Cand_fin
  δ₀ : ℝ
  δ₁ : ℝ
  δ₂ : ℝ
  δ₃ : ℝ
  δ₄ : ℝ
  δ₅ : ℝ
  δ₆ : ℝ
  ε₁ : ℝ
  η : ℝ
  hδ₀_pos : 0 < δ₀
  hδ₁_pos : 0 < δ₁
  hδ₂_pos : 0 < δ₂
  hδ₃_pos : 0 < δ₃
  hδ₄_pos : 0 < δ₄
  hδ₅_pos : 0 < δ₅
  hδ₆_pos : 0 < δ₆
  hε₁_pos : 0 < ε₁
  hη_nonneg : 0 ≤ η
  hη_lt1 : η < 1
  hδ₁_le : ∀ x ∈ closure (alphaSquare ((p : ℝ) / q, (r : ℝ) / s)),
    ∀ y ∈ Metric.sphere (0 : ℂ) 1, (∀ v ∈ E_fin, ε₁ ≤ ‖y - v‖) → δ₁ ≤ ‖x - y‖
  hδ₂_le : ∀ w ∈ G2_fin, w ∉ closure (alphaSquare ((p : ℝ) / q, (r : ℝ) / s)) →
    ∀ x ∈ closure (alphaSquare ((p : ℝ) / q, (r : ℝ) / s)), δ₂ ≤ ‖w - x‖
  hδ₃_le : ∀ w ∈ G2_fin, w ∈ closure (alphaSquare ((p : ℝ) / q, (r : ℝ) / s)) →
    ‖w‖ < 1 → δ₃ ≤ 1 - ‖w‖
  hδ₄_le : ∀ w ∈ Cand_fin, ‖w‖ < 1 → δ₄ ≤ 1 - ‖w‖
  hδ₅_le : ∀ w ∈ Cand_fin, ‖w‖ = 1 →
    ∀ x ∈ closure (alphaSquare ((p : ℝ) / q, (r : ℝ) / s)), δ₅ ≤ ‖w - x‖
  hδ₆_le : ∀ w ∈ Cand_fin, 1 < ‖w‖ → δ₆ ≤ ‖w‖ - 1
  hε₁_le_one_eighth : ε₁ ≤ 1 / 8
  hε₁_le_d2 : ε₁ ≤ δ₂ / 8
  hε₁_le_d3 : ε₁ ≤ δ₃ / 8
  hε₁_le_d4 : ε₁ ≤ δ₄ / 8
  hε₁_le_d5 : ε₁ ≤ δ₅ / 8
  hε₁_le_d6 : ε₁ ≤ δ₆ / 8
  hδ₀_le_one_sixteenth : δ₀ ≤ 1 / 16
  hδ₀_le_d1 : δ₀ ≤ δ₁ / 16
  hδ₀_le_eps1 : δ₀ ≤ ε₁ / 16
  hδ₀_le_d4 : δ₀ ≤ δ₄ / 16
  hη_eq : η = 1 - min (δ₄ / 2) (1 / 4)

private lemma exists_boundaryGridParams {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) :
    Nonempty (BoundaryGridParams p q r s) := by
  classical
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  have hK_comp : IsCompact (closure (alphaSquare α)) :=
    AlphaHurwitzContFract.isCompact_closure_square α
  have hK_ne : (closure (alphaSquare α)).Nonempty :=
    ⟨0, subset_closure (AlphaHurwitzContFract.zero_mem_square_of_mem_admissibleSet hα)⟩
  let E_fin : Finset ℂ := (AlphaHurwitzContFract.finite_closure_square_inter_sphere hα).toFinset
  have hE_mem : ∀ v : ℂ, v ∈ E_fin ↔ v ∈ closure (alphaSquare α) ∧ ‖v‖ = 1 := by
    intro v
    simp only [E_fin, Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_sphere,
      dist_zero_right]
    rfl
  have hE_grid : ∀ v ∈ E_fin, IsRatGridPoint q s v := by
    intro v hv
    obtain ⟨hv_cl, hv_norm⟩ := (hE_mem v).mp hv
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rcases AlphaHurwitzContFract.eq_corner_of_mem_closure_square_inter_sphere hα hv_cl hv_norm with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(p : ℤ) - q, r, ?_, h2⟩; rw [h1]; push_cast; field_simp [hqR]
    · refine ⟨p, (r : ℤ) - s, h1, ?_⟩; rw [h2]; push_cast; field_simp [hsR]
    · refine ⟨(p : ℤ) - q, (r : ℤ) - s, ?_, ?_⟩
      · rw [h1]; push_cast; field_simp [hqR]
      · rw [h2]; push_cast; field_simp [hsR]
  let G2_fin : Finset ℂ := (finite_isRatGridPoint_norm_le hq hs 2).toFinset
  have hG2_mem : ∀ w : ℂ, IsRatGridPoint q s w → ‖w‖ ≤ 2 → w ∈ G2_fin := fun w h1 h2 ↦
    (Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩
  let W_out : Finset ℂ := G2_fin.filter (fun w ↦ w ∉ closure (alphaSquare α))
  have hδ2_ex : ∃ δ₂ > 0, ∀ w ∈ W_out, ∀ x ∈ closure (alphaSquare α), δ₂ ≤ ‖w - x‖ := by
    have hstep : ∀ w : ℂ, ∃ δ > 0, w ∈ W_out → ∀ x ∈ closure (alphaSquare α), δ ≤ ‖w - x‖ := by
      intro w
      by_cases hw : w ∈ W_out
      · obtain ⟨δ, h1, h2⟩ := exists_dist_pos_from_compact hK_comp hK_ne (Finset.mem_filter.mp hw).2
        exact ⟨δ, h1, fun _ ↦ h2⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hw⟩
    choose f hf_pos hf_le using hstep
    obtain ⟨δ₂, hδ₂_pos, hδ₂_min⟩ := exists_positive_min_on_finset W_out f (fun w _ ↦ hf_pos w)
    exact ⟨δ₂, hδ₂_pos, fun w hw x hx ↦ le_trans (hδ₂_min w hw) (hf_le w hw x hx)⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le_raw⟩ := hδ2_ex
  let W_in : Finset ℂ := G2_fin.filter (fun w ↦ w ∈ closure (alphaSquare α) ∧ ‖w‖ < 1)
  obtain ⟨δ₃, hδ₃_pos, hδ₃_le_raw⟩ := exists_positive_min_on_finset W_in (fun w ↦ 1 - ‖w‖)
    (fun w hw ↦ sub_pos.mpr (Finset.mem_filter.mp hw).2.2)
  let Z3_fin : Finset GaussianInt :=
    ((Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).image
      (fun p : ℤ × ℤ ↦ (⟨p.1, p.2⟩ : GaussianInt))).filter (fun z ↦ ‖(z : ℂ)‖ ≤ 3)
  have hZ3_mem : ∀ z : GaussianInt, ‖(z : ℂ)‖ ≤ 3 → z ∈ Z3_fin := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(z.re, z.im),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, rfl⟩, hz⟩
    · have hre := Complex.abs_re_le_norm (z : ℂ); rw [← GaussianInt.intCast_re] at hre
      have h1 : (-4 : ℝ) ≤ (z.re : ℝ) := by linarith [(abs_le.mp hre).1]
      have h2 : (z.re : ℝ) ≤ (4 : ℝ) := by linarith [(abs_le.mp hre).2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · have him := Complex.abs_im_le_norm (z : ℂ); rw [← GaussianInt.intCast_im] at him
      have h1 : (-4 : ℝ) ≤ (z.im : ℝ) := by linarith [(abs_le.mp him).1]
      have h2 : (z.im : ℝ) ≤ (4 : ℝ) := by linarith [(abs_le.mp him).2]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  let Cand_fin : Finset ℂ :=
    (E_fin ×ˢ Z3_fin).image (fun p : ℂ × GaussianInt ↦ (p.1 + (p.2 : ℂ))⁻¹)
  let W_inv : Finset ℂ := Cand_fin.filter (fun w ↦ ‖w‖ < 1)
  obtain ⟨δ₄, hδ₄_pos, hδ₄_le_raw⟩ := exists_positive_min_on_finset W_inv (fun w ↦ 1 - ‖w‖)
    (fun w hw ↦ sub_pos.mpr (Finset.mem_filter.mp hw).2)
  let W_sph : Finset ℂ := Cand_fin.filter (fun w ↦ ‖w‖ = 1)
  have hWsph_not_cl : ∀ w ∈ W_sph, w ∉ closure (alphaSquare α) := by
    intro w hw hw_cl
    obtain ⟨hw_cand, hw_norm⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_image.mp hw_cand with ⟨p_pair, hp_prod, rfl⟩
    have hvE : p_pair.1 ∈ E_fin := (Finset.mem_product.mp hp_prod).1
    obtain ⟨hv_cl, hv_norm⟩ := (hE_mem p_pair.1).mp hvE
    have hinv_sub : ((p_pair.1 + (p_pair.2 : ℂ))⁻¹)⁻¹ - (p_pair.2 : ℂ) = p_pair.1 := by
      rw [inv_inv, add_sub_cancel_right]
    have hlt := AlphaHurwitzContFract.norm_inv_sub_lt_one_of_rat_fst hα
      ⟨(p : ℚ) / q, by dsimp [α]; push_cast; rfl⟩ hw_cl hw_norm
      (b := p_pair.2) (by rw [hinv_sub]; exact hv_cl)
    rw [hinv_sub, hv_norm] at hlt
    exact lt_irrefl 1 hlt
  have hδ5_ex : ∃ δ₅ > 0, ∀ w ∈ W_sph, ∀ x ∈ closure (alphaSquare α), δ₅ ≤ ‖w - x‖ := by
    have hstep : ∀ w : ℂ, ∃ δ > 0, w ∈ W_sph → ∀ x ∈ closure (alphaSquare α), δ ≤ ‖w - x‖ := by
      intro w
      by_cases hw : w ∈ W_sph
      · obtain ⟨δ, h1, h2⟩ := exists_dist_pos_from_compact hK_comp hK_ne (hWsph_not_cl w hw)
        exact ⟨δ, h1, fun _ ↦ h2⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hw⟩
    choose f hf_pos hf_le using hstep
    obtain ⟨δ₅, hδ₅_pos, hδ₅_min⟩ := exists_positive_min_on_finset W_sph f (fun w _ ↦ hf_pos w)
    exact ⟨δ₅, hδ₅_pos, fun w hw x hx ↦ le_trans (hδ₅_min w hw) (hf_le w hw x hx)⟩
  obtain ⟨δ₅, hδ₅_pos, hδ₅_le_raw⟩ := hδ5_ex
  let W_gt : Finset ℂ := Cand_fin.filter (fun w ↦ 1 < ‖w‖)
  obtain ⟨δ₆, hδ₆_pos, hδ₆_le_raw⟩ := exists_positive_min_on_finset W_gt (fun w ↦ ‖w‖ - 1)
    (fun w hw ↦ sub_pos.mpr (Finset.mem_filter.mp hw).2)
  let ε₁ : ℝ := min (min (min δ₂ δ₃) (min δ₄ δ₅)) (min δ₆ 1) / 8
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  let S_far : Set ℂ := Metric.sphere (0 : ℂ) 1 \ ⋃ v ∈ E_fin, Metric.ball v ε₁
  have hSfar_comp : IsCompact S_far :=
    (isCompact_sphere (0 : ℂ) 1).diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hδ1_ex : ∃ δ₁ > 0, ∀ x ∈ closure (alphaSquare α), ∀ y ∈ S_far, δ₁ ≤ ‖x - y‖ := by
    by_cases hSfar_ne : S_far.Nonempty
    · have hprod_comp : IsCompact ((fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) ''
          (closure (alphaSquare α) ×ˢ S_far)) :=
        (hK_comp.prod hSfar_comp).image (continuous_fst.sub continuous_snd).norm
      obtain ⟨_, ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩, hd_min⟩ :=
        hprod_comp.exists_isLeast ((hK_ne.prod hSfar_ne).image _)
      have hxy_ne : x₀ ≠ y₀ := by
        intro heq; subst heq
        have hx₀_sph : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy₀.1
        exact hy₀.2 (Set.mem_iUnion₂.mpr ⟨x₀, (hE_mem x₀).mpr ⟨hx₀, hx₀_sph⟩,
          Metric.mem_ball_self hε₁_pos⟩)
      refine ⟨‖x₀ - y₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne), fun x hx y hy ↦ ?_⟩
      exact hd_min ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hSfar_ne
      exact ⟨1, zero_lt_one, fun _ _ y hy ↦ by simp [hSfar_ne] at hy⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le_raw⟩ := hδ1_ex
  let δ₀ : ℝ := min (min δ₁ ε₁) (min δ₄ 1) / 16
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let η : ℝ := 1 - min (δ₄ / 2) (1 / 4)
  refine ⟨⟨E_fin, G2_fin, Z3_fin, Cand_fin, hE_mem, hE_grid, hG2_mem, hZ3_mem,
    fun v hv z hz ↦ Finset.mem_image.mpr ⟨(v, z), Finset.mem_product.mpr ⟨hv, hz⟩, rfl⟩,
    δ₀, δ₁, δ₂, δ₃, δ₄, δ₅, δ₆, ε₁, η, hδ₀_pos, hδ₁_pos, hδ₂_pos, hδ₃_pos, hδ₄_pos, hδ₅_pos,
    hδ₆_pos, hε₁_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl⟩⟩
  · dsimp [η]; linarith [min_le_right (δ₄ / 2) (1 / 4)]
  · dsimp [η]; linarith [lt_min (half_pos hδ₄_pos) (by positivity : (0 : ℝ) < 1 / 4)]
  · intro x hx y hy hfar
    refine hδ₁_le_raw x hx y ⟨hy, ?_⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop, not_exists, not_and]
    exact fun v hv ↦ not_lt.mpr (hfar v hv)
  · intro w hw hw_not x hx
    exact hδ₂_le_raw w (Finset.mem_filter.mpr ⟨hw, hw_not⟩) x hx
  · intro w hw hw_cl hw_lt1
    exact hδ₃_le_raw w (Finset.mem_filter.mpr ⟨hw, hw_cl, hw_lt1⟩)
  · intro w hw hw_lt1
    exact hδ₄_le_raw w (Finset.mem_filter.mpr ⟨hw, hw_lt1⟩)
  · intro w hw hw_eq1 x hx
    exact hδ₅_le_raw w (Finset.mem_filter.mpr ⟨hw, hw_eq1⟩) x hx
  · intro w hw hw_gt1
    exact hδ₆_le_raw w (Finset.mem_filter.mpr ⟨hw, hw_gt1⟩)
  · have := min_le_right (min (min δ₂ δ₃) (min δ₄ δ₅)) (min δ₆ 1)
    have := min_le_right δ₆ 1; dsimp [ε₁]; linarith
  · have := min_le_left (min (min δ₂ δ₃) (min δ₄ δ₅)) (min δ₆ 1)
    have := min_le_left (min δ₂ δ₃) (min δ₄ δ₅)
    have := min_le_left δ₂ δ₃; dsimp [ε₁]; linarith
  · have := min_le_left (min (min δ₂ δ₃) (min δ₄ δ₅)) (min δ₆ 1)
    have := min_le_left (min δ₂ δ₃) (min δ₄ δ₅)
    have := min_le_right δ₂ δ₃; dsimp [ε₁]; linarith
  · have := min_le_left (min (min δ₂ δ₃) (min δ₄ δ₅)) (min δ₆ 1)
    have := min_le_right (min δ₂ δ₃) (min δ₄ δ₅)
    have := min_le_left δ₄ δ₅; dsimp [ε₁]; linarith
  · have := min_le_left (min (min δ₂ δ₃) (min δ₄ δ₅)) (min δ₆ 1)
    have := min_le_right (min δ₂ δ₃) (min δ₄ δ₅)
    have := min_le_right δ₄ δ₅; dsimp [ε₁]; linarith
  · have := min_le_right (min (min δ₂ δ₃) (min δ₄ δ₅)) (min δ₆ 1)
    have := min_le_left δ₆ 1; dsimp [ε₁]; linarith
  · have := min_le_right (min δ₁ ε₁) (min δ₄ 1)
    have := min_le_right δ₄ 1; dsimp [δ₀]; linarith
  · have := min_le_left (min δ₁ ε₁) (min δ₄ 1)
    have := min_le_left δ₁ ε₁; dsimp [δ₀]; linarith
  · have := min_le_left (min δ₁ ε₁) (min δ₄ 1)
    have := min_le_right δ₁ ε₁; dsimp [δ₀]; linarith
  · have := min_le_right (min δ₁ ε₁) (min δ₄ 1)
    have := min_le_left δ₄ 1; dsimp [δ₀]; linarith

/-- **1-step boundary transition**: if $G_m$ has radius $\le \delta_0$ and meets $C_1(0)$, and
$G_{m+1}$ also has radius $\le \delta_0$, then $G_{m+1}$ is disjoint from $C_1(0)$. -/
private lemma boundary_step_disjoint {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) (P : BoundaryGridParams p q r s)
    {A₀ : ℤ} {B₀ : GaussianInt} {zs : ℕ → GaussianInt} {N m : ℕ}
    (hB₀ : B₀ ≠ 0)
    (hchain : IsValidOrbitChain ((p : ℝ) / q, (r : ℝ) / s) p q r s
      (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs N)
    (hm1 : m + 1 ≤ N)
    (hm_prev : orbitCoeffPrevA A₀ B₀ zs m ≠ 0)
    (hm1_prev : orbitCoeffPrevA A₀ B₀ zs (m + 1) ≠ 0)
    (hr_m : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
      ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) ≤ P.δ₀)
    (hr_m1 : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ))
      ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) ≤ P.δ₀)
    (hsph_m : (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
      ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) ∩ Metric.sphere (0 : ℂ) 1).Nonempty) :
    genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ))
      ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  have hB0_pos : 0 < ‖(B₀ : ℂ)‖ :=
    norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)
  have hm_pos : 1 ≤ m := by
    cases m with
    | zero => exact absurd rfl hm_prev
    | succ k => omega
  obtain ⟨a, ha_orb, ha_sq⟩ := hchain.2.2 m (Finset.mem_Icc.mpr ⟨hm_pos, Nat.le_of_succ_le hm1⟩)
  obtain ⟨b, hbG, hb_sph⟩ := hsph_m
  have hbG_circ : b ∈ genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
      ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) := hbG
  have haG := orbitSetSeq_subset_genCircleM A₀ B₀ zs m ha_orb
  let am_c : ℝ := 2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ)
  let bm_c : ℂ := ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
  let cm_c : ℝ := 2 * (orbitCoeffA A₀ B₀ zs m : ℝ)
  have hdiscm : am_c * cm_c < ‖bm_c‖ ^ 2 := by
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs m
    dsimp [am_c, bm_c, cm_c]; linarith [pow_pos hB0_pos 2]
  rw [genCircleM_eq_sphere
    (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm_prev)) hdiscm] at haG hbG
  have hab_dist : ‖a - b‖ ≤ 2 * P.δ₀ := by
    have h1 : dist a (bm_c / (am_c : ℂ)) = Complex.genCircleRadius am_c bm_c cm_c := haG
    have h2 : dist b (bm_c / (am_c : ℂ)) = Complex.genCircleRadius am_c bm_c cm_c := hbG
    calc ‖a - b‖ = dist a b := (dist_eq_norm a b).symm
      _ ≤ dist a (bm_c / (am_c : ℂ)) + dist b (bm_c / (am_c : ℂ)) := dist_triangle_right _ _ _
      _ ≤ 2 * P.δ₀ := by linarith [hr_m]
  have hb_near : ∃ v ∈ P.E_fin, ‖b - v‖ < P.ε₁ := by
    by_contra hnot; push Not at hnot
    have hge := P.hδ₁_le a (subset_closure ha_sq) b hb_sph hnot
    linarith [P.hδ₀_le_d1, P.hδ₁_pos]
  obtain ⟨v, hvE, hbv⟩ := hb_near
  have hb0 : b ≠ 0 := by intro h0; subst h0; simp at hb_sph
  have hb_norm : ‖b‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hb_sph
  have hb_inv : b⁻¹ = star b := by
    have hmul : b * star b = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul |>.symm
  have hbinv_dist : ‖b⁻¹ - star v‖ < P.ε₁ := by
    rw [hb_inv, ← star_sub, norm_star]; exact hbv
  let b'_m : ℂ := b⁻¹ - ((zs m : GaussianInt) : ℂ)
  have hb'_mem := mem_next_genCircleM_of_mem_ne_zero (A₀ := A₀) (B₀ := B₀) (zs := zs) m hbG_circ hb0
  obtain ⟨c, hc_orb, hc_sq⟩ := hchain.2.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm1⟩)
  have hcG := orbitSetSeq_subset_genCircleM A₀ B₀ zs (m + 1) hc_orb
  let am1_c : ℝ := 2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ)
  let bm1_c : ℂ := ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
  let cm1_c : ℝ := 2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)
  have hdiscm1 : am1_c * cm1_c < ‖bm1_c‖ ^ 2 := by
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs (m + 1)
    dsimp only [am1_c, bm1_c, cm1_c]; linarith [pow_pos hB0_pos 2]
  have hsph_eq1 := genCircleM_eq_sphere
    (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm1_prev)) hdiscm1
  rw [hsph_eq1] at hb'_mem hcG
  have hb'c_dist : ‖b'_m - c‖ ≤ 2 * P.δ₀ := by
    have h1 : dist b'_m (bm1_c / (am1_c : ℂ)) = Complex.genCircleRadius am1_c bm1_c cm1_c := hb'_mem
    have h2 : dist c (bm1_c / (am1_c : ℂ)) = Complex.genCircleRadius am1_c bm1_c cm1_c := hcG
    calc ‖b'_m - c‖ = dist b'_m c := (dist_eq_norm _ _).symm
      _ ≤ dist b'_m (bm1_c / (am1_c : ℂ)) + dist c (bm1_c / (am1_c : ℂ)) :=
          dist_triangle_right _ _ _
      _ ≤ 2 * P.δ₀ := by linarith [hr_m1]
  let w : ℂ := star v - ((zs m : GaussianInt) : ℂ)
  have hwb' : ‖w - b'_m‖ < P.ε₁ := by
    have heq : w - b'_m = star v - b⁻¹ := by dsimp [w, b'_m]; ring
    rw [heq, norm_sub_rev]; exact hbinv_dist
  have hwc : ‖w - c‖ < P.ε₁ + 2 * P.δ₀ := by
    calc ‖w - c‖ ≤ ‖w - b'_m‖ + ‖b'_m - c‖ :=
          by simpa [sub_add_sub_cancel] using norm_add_le (w - b'_m) (b'_m - c)
      _ < P.ε₁ + 2 * P.δ₀ := by linarith
  have hc_norm : ‖c‖ ≤ 1 := norm_le_one_of_mem_square_of_mem_admissibleSet hα hc_sq
  have hw_le2 : ‖w‖ ≤ 2 := by
    have : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa using norm_add_le (w - c) c
    linarith [P.hε₁_le_one_eighth, P.hδ₀_le_one_sixteenth]
  have hw_G2 : w ∈ P.G2_fin :=
    P.hG2_mem w (isRatGridPoint_star_sub hq hs (P.hE_grid v hvE) (zs m)) hw_le2
  have hw_cl : w ∈ closure (alphaSquare α) := by
    by_contra hnot_cl
    have hge := P.hδ₂_le w hw_G2 hnot_cl c (subset_closure hc_sq)
    linarith [P.hε₁_le_d2, P.hδ₀_le_eps1, P.hδ₂_pos]
  obtain ⟨hv_cl, hv_norm⟩ := (P.hE_mem v).mp hvE
  have hv_inv : v⁻¹ = star v := by
    have hmul : v * star v = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv_norm]; norm_num
    exact eq_inv_of_mul_eq_one_right hmul |>.symm
  have hw_lt1 : ‖w‖ < 1 := by
    have hlt := AlphaHurwitzContFract.norm_inv_sub_lt_one_of_rat_fst hα
      ⟨(p : ℚ) / q, by dsimp [α]; push_cast; rfl⟩ hv_cl hv_norm
      (b := zs m) (by rw [hv_inv]; exact hw_cl)
    rwa [hv_inv] at hlt
  have hw_le_d3 : ‖w‖ ≤ 1 - P.δ₃ := by linarith [P.hδ₃_le w hw_G2 hw_cl hw_lt1]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hyG hy_sph
  rw [hsph_eq1] at hyG
  have hyb'_dist : ‖y - b'_m‖ ≤ 2 * P.δ₀ := by
    have h1 : dist y (bm1_c / (am1_c : ℂ)) = Complex.genCircleRadius am1_c bm1_c cm1_c := hyG
    have h2 : dist b'_m (bm1_c / (am1_c : ℂ)) = Complex.genCircleRadius am1_c bm1_c cm1_c := hb'_mem
    calc ‖y - b'_m‖ = dist y b'_m := (dist_eq_norm _ _).symm
      _ ≤ dist y (bm1_c / (am1_c : ℂ)) + dist b'_m (bm1_c / (am1_c : ℂ)) :=
          dist_triangle_right _ _ _
      _ ≤ 2 * P.δ₀ := by linarith [hr_m1]
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy_sph
  have hy_lt1 : ‖y‖ < 1 := by
    calc ‖y‖ ≤ ‖y - b'_m‖ + ‖b'_m - w‖ + ‖w‖ := by
          have t1 : ‖y‖ ≤ ‖y - b'_m‖ + ‖b'_m‖ := by simpa using norm_add_le (y - b'_m) b'_m
          have t2 : ‖b'_m‖ ≤ ‖b'_m - w‖ + ‖w‖ := by simpa using norm_add_le (b'_m - w) w
          linarith
      _ < 2 * P.δ₀ + P.ε₁ + (1 - P.δ₃) := by rw [norm_sub_rev b'_m w]; linarith
      _ < 1 := by linarith [P.hε₁_le_d3, P.hδ₀_le_eps1, P.hδ₃_pos]
  linarith

/-- **Disjoint-to-intersecting contraction**: if $G_m$ is disjoint from $C_1(0)$ and $G_{m+1}$
meets $C_1(0)$ (both having radius $\le \delta_0$), then $|A_m| \le \eta^2 |A_{m-1}|$. -/
private lemma boundary_step_contract {p q r s : ℕ}
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) (P : BoundaryGridParams p q r s)
    {A₀ : ℤ} {B₀ : GaussianInt} {zs : ℕ → GaussianInt} {N m : ℕ}
    (hB₀ : B₀ ≠ 0)
    (hchain : IsValidOrbitChain ((p : ℝ) / q, (r : ℝ) / s) p q r s
      (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs N)
    (hm1 : m + 1 ≤ N)
    (hm_prev : orbitCoeffPrevA A₀ B₀ zs m ≠ 0)
    (hm1_prev : orbitCoeffPrevA A₀ B₀ zs (m + 1) ≠ 0)
    (hr_m : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
      ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) ≤ P.δ₀)
    (hr_m1 : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ))
      ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) ≤ P.δ₀)
    (hdisj_m : genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ))
      ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m : ℝ)) ∩ Metric.sphere (0 : ℂ) 1 = ∅)
    (hsph_m1 : (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ))
      ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)) ∩ Metric.sphere (0 : ℂ) 1).Nonempty) :
    |(orbitCoeffA A₀ B₀ zs m : ℝ)| ≤
      P.η ^ 2 * |(orbitCoeffPrevA A₀ B₀ zs m : ℝ)| := by
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  have hB0_pos : 0 < ‖(B₀ : ℂ)‖ :=
    norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)
  have hm_pos : 1 ≤ m := by
    cases m with
    | zero => exact absurd rfl hm_prev
    | succ k => omega
  let am_c : ℝ := 2 * (orbitCoeffPrevA A₀ B₀ zs m : ℝ)
  let bm_c : ℂ := ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)
  let cm_c : ℝ := 2 * (orbitCoeffA A₀ B₀ zs m : ℝ)
  have ham_ne : am_c ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm_prev)
  have hdiscm : am_c * cm_c < ‖bm_c‖ ^ 2 := by
    have hd := orbitCoeff_real_discriminant A₀ B₀ zs m
    dsimp [am_c, bm_c, cm_c]; linarith [pow_pos hB0_pos 2]
  let mk : ℂ := bm_c / (am_c : ℂ)
  let rk : ℝ := Complex.genCircleRadius am_c bm_c cm_c
  have hrk_pos : 0 < rk := Complex.genCircleRadius_pos ham_ne hdiscm
  have hsph_eqm := genCircleM_eq_sphere ham_ne hdiscm
  obtain ⟨a, ha_orb, ha_sq⟩ := hchain.2.2 m (Finset.mem_Icc.mpr ⟨hm_pos, Nat.le_of_succ_le hm1⟩)
  have haG := orbitSetSeq_subset_genCircleM A₀ B₀ zs m ha_orb
  rw [hsph_eqm] at haG
  have hmk_rk_lt1 : ‖mk‖ + rk < 1 := by
    by_contra hge; push Not at hge
    obtain ⟨p', hp1, hp2⟩ := sphere_inter_sphere_nonempty_of_mem_and_le hrk_pos haG
      (norm_le_one_of_mem_square_of_mem_admissibleSet hα ha_sq) hge
    dsimp only [rk] at hp1
    rw [Complex.genCircleRadius_def, ← hsph_eqm] at hp1
    exact Set.eq_empty_iff_forall_notMem.mp hdisj_m p' ⟨hp1, hp2⟩
  obtain ⟨b, hbG1, hb_sph⟩ := hsph_m1
  have hb_norm : ‖b‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hb_sph
  have hB_eq : star bm_c - ((cm_c : ℝ) : ℂ) * ((zs m : GaussianInt) : ℂ) =
      ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ) := by
    dsimp only [bm_c, cm_c]
    rw [orbitCoeffB_succ, GaussianInt.toComplex_sub, GaussianInt.toComplex_star,
      GaussianInt.toComplex_mul]
    simp [GaussianInt.toComplex_def]
  have hC_eq : Complex.genCircleQuad cm_c (star bm_c) am_c ((zs m : GaussianInt) : ℂ) =
      2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ) := by
    dsimp only [am_c, bm_c, cm_c]
    rw [orbitCoeffA_succ, Complex.genCircleQuad_apply]
    have hre : (star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)).re *
        ((zs m : GaussianInt) : ℂ).re +
        (star ((orbitCoeffB A₀ B₀ zs m : GaussianInt) : ℂ)).im *
        ((zs m : GaussianInt) : ℂ).im =
        ((orbitCoeffB A₀ B₀ zs m * zs m).re : ℝ) := by
      rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def, Complex.star_def]
      simp [Zsqrtd.re_mul]
    rw [hre]; push_cast
    rw [← HurwitzContFract.norm_toComplex_sq_eq_norm, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [orbitCoeffPrevA_succ, ← hB_eq, ← hC_eq, ← image_sub_genCircleM] at hbG1
  obtain ⟨xinv, hxinv_img, hxb⟩ := hbG1
  have hxinv_ne : xinv ≠ 0 := by
    intro h0; subst h0
    suffices am_c = 0 from ham_ne this
    simpa [genCircleM_def, Complex.genCircleQuad_apply] using hxinv_img
  have hxinv_mem : xinv ∈ genCircleM cm_c (star bm_c) am_c \ {0} := ⟨hxinv_img, hxinv_ne⟩
  rw [← image_inv_sdiff_zero_genCircleM, Set.mem_image] at hxinv_mem
  obtain ⟨x, ⟨hxG, hx0⟩, hxinv_eq⟩ := hxinv_mem
  have hxG_sph : x ∈ Metric.sphere mk rk := by
    dsimp [mk, rk]; rw [Complex.genCircleRadius_def, ← hsph_eqm]; exact hxG
  have hx_dist_mk : ‖x - mk‖ = rk := by simpa [Metric.mem_sphere, dist_eq_norm] using hxG_sph
  have hmk_le_η : ‖mk‖ ≤ P.η := by
    by_cases hx_half : ‖x‖ ≤ 1 / 2
    · have htri : ‖mk‖ ≤ ‖mk - x‖ + ‖x‖ := by simpa using norm_add_le (mk - x) x
      rw [norm_sub_rev, hx_dist_mk] at htri
      have hmin_le := min_le_right (P.δ₄ / 2) (1 / 4)
      linarith [P.hη_eq, hr_m, P.hδ₀_le_one_sixteenth]
    · push Not at hx_half
      have hx_norm_pos : 0 < ‖x‖ := by linarith
      have hbz_eq : b + ((zs m : GaussianInt) : ℂ) = x⁻¹ := by
        have h1 : xinv - ((zs m : GaussianInt) : ℂ) = b := hxb
        rw [← hxinv_eq] at h1
        linear_combination -h1
      have hx_lt1 : ‖x‖ < 1 := by
        have t := norm_add_le (x - mk) mk; rw [sub_add_cancel] at t; linarith
      have hbz_norm_gt1 : 1 < ‖b + ((zs m : GaussianInt) : ℂ)‖ := by
        rw [hbz_eq, norm_inv, ← one_div]; exact one_lt_one_div hx_norm_pos hx_lt1
      have hbz_norm_lt2 : ‖b + ((zs m : GaussianInt) : ℂ)‖ < 2 := by
        rw [hbz_eq, norm_inv, ← one_div, div_lt_iff₀ hx_norm_pos]; linarith
      have hzm_Z3 : zs m ∈ P.Z3_fin := by
        refine P.hZ3_mem (zs m) ?_
        have t := norm_add_le (b + ((zs m : GaussianInt) : ℂ)) (-b)
        simp only [add_neg_cancel_comm, norm_neg] at t
        linarith [hb_norm]
      obtain ⟨c, hc_orb, hc_sq⟩ := hchain.2.2 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hm1⟩)
      have hcG := orbitSetSeq_subset_genCircleM A₀ B₀ zs (m + 1) hc_orb
      let am1_c : ℝ := 2 * (orbitCoeffPrevA A₀ B₀ zs (m + 1) : ℝ)
      let bm1_c : ℂ := ((orbitCoeffB A₀ B₀ zs (m + 1) : GaussianInt) : ℂ)
      let cm1_c : ℝ := 2 * (orbitCoeffA A₀ B₀ zs (m + 1) : ℝ)
      have hdiscm1 : am1_c * cm1_c < ‖bm1_c‖ ^ 2 := by
        have hd := orbitCoeff_real_discriminant A₀ B₀ zs (m + 1)
        dsimp only [am1_c, bm1_c, cm1_c]; linarith [pow_pos hB0_pos 2]
      rw [genCircleM_eq_sphere (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm1_prev)) hdiscm1]
        at hcG
      have hcb_dist : ‖c - b‖ ≤ 2 * P.δ₀ := by
        have h1 : dist c (bm1_c / (am1_c : ℂ)) = Complex.genCircleRadius am1_c bm1_c cm1_c := hcG
        have h2 : dist b (bm1_c / (am1_c : ℂ)) = Complex.genCircleRadius am1_c bm1_c cm1_c := by
          have hbG1' : b ∈ genCircleM am1_c bm1_c cm1_c := by
            dsimp only [am1_c, bm1_c, cm1_c]
            rw [orbitCoeffPrevA_succ, ← hB_eq, ← hC_eq, ← image_sub_genCircleM]
            have hxinv_in : x⁻¹ ∈ genCircleM cm_c (star bm_c) am_c \ {0} := by
              rw [← image_inv_sdiff_zero_genCircleM]
              exact Set.mem_image_of_mem _ ⟨hxG, hx0⟩
            have hxb' : (fun z ↦ z - ((zs m : GaussianInt) : ℂ)) x⁻¹ = b := by
              rw [hxinv_eq]; exact hxb
            exact ⟨x⁻¹, hxinv_in.1, hxb'⟩
          rwa [genCircleM_eq_sphere
            (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm1_prev)) hdiscm1] at hbG1'
        calc ‖c - b‖ = dist c b := (dist_eq_norm _ _).symm
          _ ≤ dist c (bm1_c / (am1_c : ℂ)) + dist b (bm1_c / (am1_c : ℂ)) :=
              dist_triangle_right _ _ _
          _ ≤ 2 * P.δ₀ := by linarith [hr_m1]
      have hb_near : ∃ v ∈ P.E_fin, ‖b - v‖ < P.ε₁ := by
        by_contra hnot; push Not at hnot
        have hge := P.hδ₁_le c (subset_closure hc_sq) b hb_sph hnot
        linarith [P.hδ₀_le_d1, P.hδ₁_pos]
      obtain ⟨v, hvE, hbv⟩ := hb_near
      let w₀ : ℂ := (v + ((zs m : GaussianInt) : ℂ))⁻¹
      have hw₀_cand : w₀ ∈ P.Cand_fin := P.hCand_mem v hvE (zs m) hzm_Z3
      have hvz_norm : 7 / 8 < ‖v + ((zs m : GaussianInt) : ℂ)‖ := by
        have htri := norm_sub_norm_le (b + ((zs m : GaussianInt) : ℂ)) (b - v)
        have hsub : b + ((zs m : GaussianInt) : ℂ) - (b - v) =
            v + ((zs m : GaussianInt) : ℂ) := by ring
        rw [hsub] at htri
        linarith [P.hε₁_le_one_eighth]
      have hvz_ne : v + ((zs m : GaussianInt) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
      have hbz_ne : b + ((zs m : GaussianInt) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
      have hx_eq_inv : x = (b + ((zs m : GaussianInt) : ℂ))⁻¹ := by rw [hbz_eq, inv_inv]
      have hxw₀_dist : ‖x - w₀‖ < 2 * P.ε₁ := by
        have hid : x - w₀ = (v - b) /
            ((b + ((zs m : GaussianInt) : ℂ)) * (v + ((zs m : GaussianInt) : ℂ))) := by
          rw [hx_eq_inv]; dsimp [w₀]; field_simp [hbz_ne, hvz_ne]; ring
        rw [hid, norm_div, norm_mul, norm_sub_rev]
        have hden : 7 / 8 < ‖b + ((zs m : GaussianInt) : ℂ)‖ *
            ‖v + ((zs m : GaussianInt) : ℂ)‖ := by nlinarith
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [P.hε₁_pos]
      have hw₀_le1 : ‖w₀‖ ≤ 1 := by
        by_contra hgt1; push Not at hgt1
        have hge := P.hδ₆_le w₀ hw₀_cand hgt1
        have htri : ‖w₀‖ ≤ ‖w₀ - x‖ + ‖x‖ := by simpa using norm_add_le (w₀ - x) x
        rw [norm_sub_rev] at htri; linarith [P.hε₁_le_d6, P.hδ₆_pos]
      have hw₀_lt1 : ‖w₀‖ < 1 := by
        refine lt_of_le_of_ne hw₀_le1 fun heq1 ↦ ?_
        have hge := P.hδ₅_le w₀ hw₀_cand heq1 a (subset_closure ha_sq)
        have hxa_dist : ‖x - a‖ ≤ 2 * P.δ₀ := by
          have h1 : dist x mk = rk := hxG_sph
          have h2 : dist a mk = rk := haG
          calc ‖x - a‖ = dist x a := (dist_eq_norm _ _).symm
            _ ≤ dist x mk + dist a mk := dist_triangle_right _ _ _
            _ ≤ 2 * P.δ₀ := by linarith [hr_m]
        have t : ‖w₀ - a‖ ≤ ‖w₀ - x‖ + ‖x - a‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w₀ - x) (x - a)
        rw [norm_sub_rev w₀ x] at t
        linarith [P.hε₁_le_d5, P.hδ₀_le_eps1, P.hδ₅_pos]
      have hw₀_d4 : ‖w₀‖ ≤ 1 - P.δ₄ := by linarith [P.hδ₄_le w₀ hw₀_cand hw₀_lt1]
      have htri : ‖mk‖ ≤ ‖mk - x‖ + ‖x - w₀‖ + ‖w₀‖ := by
        have t1 : ‖mk‖ ≤ ‖mk - x‖ + ‖x‖ := by simpa using norm_add_le (mk - x) x
        have t2 : ‖x‖ ≤ ‖x - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (x - w₀) w₀
        linarith
      rw [norm_sub_rev, hx_dist_mk] at htri
      have h3 := min_le_left (P.δ₄ / 2) (1 / 4)
      linarith [P.hη_eq, hr_m, P.hε₁_le_d4, P.hδ₀_le_d4]
  have hrk_le_η : rk ≤ P.η := by
    have hmin_le := min_le_right (P.δ₄ / 2) (1 / 4)
    linarith [P.hη_eq, hr_m, P.hδ₀_le_one_sixteenth]
  have hratio : |(orbitCoeffA A₀ B₀ zs m : ℝ)| / |(orbitCoeffPrevA A₀ B₀ zs m : ℝ)| =
      |‖mk‖ ^ 2 - rk ^ 2| := by
    have hm_sq : ‖mk‖ ^ 2 = ‖bm_c‖ ^ 2 / am_c ^ 2 := by
      dsimp [mk]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    have hr_sq : rk ^ 2 = (‖bm_c‖ ^ 2 - am_c * cm_c) / am_c ^ 2 := by
      dsimp [rk]; rw [Complex.genCircleRadius_def, div_pow, Real.sq_sqrt (by linarith), sq_abs]
    rw [← abs_div]; congr 1; rw [hm_sq, hr_sq]; dsimp [am_c, cm_c]
    field_simp [Int.cast_ne_zero.mpr hm_prev]; ring
  have habs_le_η2 : |‖mk‖ ^ 2 - rk ^ 2| ≤ P.η ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg mk, P.hη_nonneg]
  have ha_pos : 0 < |(orbitCoeffPrevA A₀ B₀ zs m : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr hm_prev)
  rw [← hratio, div_le_iff₀ ha_pos] at habs_le_η2
  exact habs_le_η2

/-- Minimal-counterexample integer bound on $|A_{m-1}|$ in the boundary case. -/
private lemma boundary_prevA_bound {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) (P : BoundaryGridParams p q r s)
    {A₀ : ℤ} {B₀ : GaussianInt} {zs : ℕ → GaussianInt} {N : ℕ}
    (hB₀ : B₀ ≠ 0) (hB₀_norm : B₀.norm ≤ (q : ℤ) ^ 2 + (s : ℤ) ^ 2)
    (hchain : IsValidOrbitChain ((p : ℝ) / q, (r : ℝ) / s) p q r s
      (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs N) :
    let Bmax : ℝ := (q : ℝ) + s + 1
    let Acut : ℤ := ⌈(2 * Bmax) / (1 - P.η ^ 2)⌉ + ⌈Bmax / (2 * P.δ₀)⌉ + 2 * ⌈Bmax⌉ + 4
    let Acut₁ : ℤ := 6 * Acut + ⌈Bmax⌉ + 1
    ∀ m ≤ N, |orbitCoeffPrevA A₀ B₀ zs m| ≤ 6 * Acut₁ + ⌈Bmax⌉ + 1 := by
  classical
  intro Bmax Acut Acut₁
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  have hBmax_pos : 0 < Bmax := by dsimp [Bmax]; positivity
  have hBmax_gt2 : 2 < Bmax := by
    have : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hq)
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hs)
    dsimp [Bmax]; linarith
  have hB0_pos : 0 < ‖(B₀ : ℂ)‖ :=
    norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)
  have hB0_le : ‖(B₀ : ℂ)‖ ≤ Bmax := by
    have hsq : ‖(B₀ : ℂ)‖ ^ 2 ≤ Bmax ^ 2 := by
      rw [HurwitzContFract.norm_toComplex_sq_eq_norm]
      have hR : (B₀.norm : ℝ) ≤ (q : ℝ) ^ 2 + (s : ℝ) ^ 2 := by exact_mod_cast hB₀_norm
      dsimp [Bmax]; nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) s]
    nlinarith
  have hη2_lt1 : P.η ^ 2 < 1 := by nlinarith [P.hη_nonneg, P.hη_lt1]
  have hceil_Bmax_nonneg : 0 ≤ ⌈Bmax⌉ := Int.ceil_nonneg hBmax_pos.le
  have hceil1_nonneg : 0 ≤ ⌈(2 * Bmax) / (1 - P.η ^ 2)⌉ :=
    Int.ceil_nonneg (div_nonneg (by positivity [hBmax_pos]) (sub_nonneg.mpr hη2_lt1.le))
  have hceil2_nonneg : 0 ≤ ⌈Bmax / (2 * P.δ₀)⌉ :=
    Int.ceil_nonneg (div_nonneg hBmax_pos.le (by positivity [P.hδ₀_pos]))
  have hAcut_pos : 0 < Acut := by dsimp [Acut]; omega
  have hrad_le_δ₀ : ∀ {k : ℕ}, orbitCoeffPrevA A₀ B₀ zs k ≠ 0 →
      Acut < |orbitCoeffPrevA A₀ B₀ zs k| →
      Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) ≤ P.δ₀ := by
    intro k hk_ne hk_gt
    have hpos_rad : 0 < Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) := by
      refine Complex.genCircleRadius_pos (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hk_ne)) ?_
      have hd := orbitCoeff_real_discriminant A₀ B₀ zs k
      linarith [pow_pos hB0_pos 2]
    have hsq := orbitRadius_sq_eq (A₀ := A₀) (B₀ := B₀) (zs := zs) hk_ne
    have hA_ge : Bmax / (2 * P.δ₀) ≤ |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| := by
      have h1 : ⌈Bmax / (2 * P.δ₀)⌉ < |orbitCoeffPrevA A₀ B₀ zs k| := by
        dsimp [Acut, Bmax] at *; omega
      have h2 : ((⌈Bmax / (2 * P.δ₀)⌉ : ℤ) : ℝ) ≤ |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| := by
        exact_mod_cast h1.le
      exact le_trans (Int.le_ceil _) h2
    have hsq_le : Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) ^ 2 ≤ P.δ₀ ^ 2 := by
      rw [hsq]
      have hden : (Bmax / P.δ₀) ^ 2 ≤ 4 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) ^ 2 := by
        have : Bmax / P.δ₀ ≤ 2 * |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| := by
          rw [div_le_iff₀ (by positivity [P.hδ₀_pos])] at hA_ge
          rw [div_le_iff₀ P.hδ₀_pos]
          linarith
        nlinarith [sq_abs (orbitCoeffPrevA A₀ B₀ zs k : ℝ), div_nonneg hBmax_pos.le P.hδ₀_pos.le]
      calc ‖(B₀ : ℂ)‖ ^ 2 / (4 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) ^ 2)
          ≤ Bmax ^ 2 / (Bmax / P.δ₀) ^ 2 :=
            div_le_div₀ (sq_nonneg _) (by nlinarith) (by positivity [P.hδ₀_pos]) hden
        _ = P.δ₀ ^ 2 := by field_simp [hBmax_pos.ne', P.hδ₀_pos.ne']
    nlinarith [P.hδ₀_pos]
  by_contra hnot; push Not at hnot
  let m : ℕ := Nat.find hnot
  have hm_le : m ≤ N := (Nat.find_spec hnot).1
  have hm_gt : 6 * Acut₁ + ⌈Bmax⌉ + 1 < |orbitCoeffPrevA A₀ B₀ zs m| := (Nat.find_spec hnot).2
  have hm_min : ∀ r < m, r ≤ N → |orbitCoeffPrevA A₀ B₀ zs r| ≤ 6 * Acut₁ + ⌈Bmax⌉ + 1 := by
    intro r hr hrN; by_contra hgt
    exact Nat.find_min hnot hr ⟨hrN, not_le.mp hgt⟩
  have hm_prev : orbitCoeffPrevA A₀ B₀ zs m ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hm_gt; dsimp [Acut₁] at hm_gt; omega
  have hm_pos : 1 ≤ m := by
    cases hm_eq : m with
    | zero => rw [hm_eq] at hm_prev; exact absurd rfl hm_prev
    | succ r => omega
  obtain ⟨m', hm_succ⟩ := Nat.exists_eq_add_of_le' hm_pos
  rw [hm_succ, orbitCoeffPrevA_succ] at hm_gt hm_prev
  rw [hm_succ] at hm_le hm_min
  have hm'_meet : (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m' : ℝ))
      ((orbitCoeffB A₀ B₀ zs m' : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m' : ℝ)) ∩ closure (alphaSquare α)).Nonempty := by
    cases m' with
    | zero => simpa using initialBoundaryCircles_inter_closure_square_nonempty hq hs hchain.2.1
    | succ r =>
      obtain ⟨w, hw_orb, hw_sq⟩ :=
        hchain.2.2 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_succ_le hm_le⟩)
      exact ⟨w, orbitSetSeq_subset_genCircleM A₀ B₀ zs (r + 1) hw_orb, subset_closure hw_sq⟩
  obtain ⟨w_m', hw_m'G, hw_m'cl⟩ := hm'_meet
  have h6_m' : |orbitCoeffA A₀ B₀ zs m'| ≤ 6 * |orbitCoeffPrevA A₀ B₀ zs m'| + ⌈Bmax⌉ := by
    have h6 := abs_orbitCoeffA_le_six_mul_add (A₀ := A₀) (B₀ := B₀) (zs := zs) m' hw_m'G
      (norm_le_one_of_mem_closure_square_of_mem_admissibleSet hα hw_m'cl)
    have hR : |(orbitCoeffA A₀ B₀ zs m' : ℝ)| ≤
        ((6 * |orbitCoeffPrevA A₀ B₀ zs m'| + ⌈Bmax⌉ : ℤ) : ℝ) := by
      push_cast; linarith [hB0_le, Int.le_ceil Bmax]
    exact_mod_cast hR
  have hm'_prev : orbitCoeffPrevA A₀ B₀ zs m' ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h6_m'; dsimp [Acut₁] at hm_gt; omega
  have hm'_pos : 1 ≤ m' := by
    cases m' with
    | zero => exact absurd rfl hm'_prev
    | succ r => omega
  have hm'_ih := hm_min m' (Nat.lt_succ_self m') (Nat.le_of_succ_le hm_le)
  have hm'_gt_Acut₁ : Acut₁ < |orbitCoeffPrevA A₀ B₀ zs m'| := by omega
  have hrad_m' := hrad_le_δ₀ hm'_prev (by dsimp [Acut₁] at hm'_gt_Acut₁; omega)
  by_cases hsph_m' : (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m' : ℝ))
      ((orbitCoeffB A₀ B₀ zs m' : GaussianInt) : ℂ)
      (2 * (orbitCoeffA A₀ B₀ zs m' : ℝ)) ∩ Metric.sphere (0 : ℂ) 1).Nonempty
  · have hadd : |orbitCoeffA A₀ B₀ zs m'| ≤ |orbitCoeffPrevA A₀ B₀ zs m'| + ⌈Bmax⌉ := by
      have ha := abs_orbitCoeffA_le_add_of_inter_sphere hB₀ m' hm'_prev hsph_m'
        (le_trans hrad_m' (by linarith [P.hδ₀_le_one_sixteenth]))
      have hR : |(orbitCoeffA A₀ B₀ zs m' : ℝ)| ≤
          ((|orbitCoeffPrevA A₀ B₀ zs m'| + ⌈Bmax⌉ : ℤ) : ℝ) := by
        push_cast; linarith [hB0_le, Int.le_ceil Bmax]
      exact_mod_cast hR
    obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le' hm'_pos
    rw [orbitCoeffPrevA_succ] at hm'_prev hm'_ih hm'_gt_Acut₁ hrad_m' hsph_m' hadd
    have hm''_meet : (genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m'' : ℝ))
        ((orbitCoeffB A₀ B₀ zs m'' : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs m'' : ℝ)) ∩ closure (alphaSquare α)).Nonempty := by
      cases m'' with
      | zero => simpa using initialBoundaryCircles_inter_closure_square_nonempty hq hs hchain.2.1
      | succ r =>
        obtain ⟨w, hw_orb, hw_sq⟩ :=
          hchain.2.2 (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        exact ⟨w, orbitSetSeq_subset_genCircleM A₀ B₀ zs (r + 1) hw_orb, subset_closure hw_sq⟩
    obtain ⟨w_m'', hw_m''G, hw_m''cl⟩ := hm''_meet
    have h6_m'' : |orbitCoeffA A₀ B₀ zs m''| ≤ 6 * |orbitCoeffPrevA A₀ B₀ zs m''| + ⌈Bmax⌉ := by
      have h6 := abs_orbitCoeffA_le_six_mul_add (A₀ := A₀) (B₀ := B₀) (zs := zs) m'' hw_m''G
        (norm_le_one_of_mem_closure_square_of_mem_admissibleSet hα hw_m''cl)
      have hR : |(orbitCoeffA A₀ B₀ zs m'' : ℝ)| ≤
          ((6 * |orbitCoeffPrevA A₀ B₀ zs m''| + ⌈Bmax⌉ : ℤ) : ℝ) := by
        push_cast; linarith [hB0_le, Int.le_ceil Bmax]
      exact_mod_cast hR
    have hm''_prev : orbitCoeffPrevA A₀ B₀ zs m'' ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h6_m''; dsimp [Acut₁] at hm'_gt_Acut₁; omega
    have hm''_gt_Acut : Acut < |orbitCoeffPrevA A₀ B₀ zs m''| := by
      dsimp [Acut₁] at hm'_gt_Acut₁; omega
    have hrad_m'' := hrad_le_δ₀ hm''_prev hm''_gt_Acut
    have hdisj_m'' : genCircleM (2 * (orbitCoeffPrevA A₀ B₀ zs m'' : ℝ))
        ((orbitCoeffB A₀ B₀ zs m'' : GaussianInt) : ℂ)
        (2 * (orbitCoeffA A₀ B₀ zs m'' : ℝ)) ∩ Metric.sphere (0 : ℂ) 1 = ∅ := by
      by_contra hne_m''
      have hempty := boundary_step_disjoint hq hs hα P hB₀ hchain (by omega) hm''_prev
        (by simpa [orbitCoeffPrevA_succ] using hm'_prev) hrad_m'' hrad_m'
        (Set.nonempty_iff_ne_empty.mpr hne_m'')
      exact Set.not_nonempty_iff_eq_empty.mpr hempty hsph_m'
    have hcontr := boundary_step_contract hα P hB₀ hchain (by omega) hm''_prev
      (by simpa [orbitCoeffPrevA_succ] using hm'_prev) hrad_m'' hrad_m' hdisj_m'' hsph_m'
    have hm''_ih := hm_min m'' (by omega) (by omega)
    have hgap : 2 * Bmax ≤ (1 - P.η ^ 2) * |(orbitCoeffPrevA A₀ B₀ zs m'' : ℝ)| := by
      have h1 : ⌈(2 * Bmax) / (1 - P.η ^ 2)⌉ ≤ |orbitCoeffPrevA A₀ B₀ zs m''| := by
        dsimp [Acut, Bmax] at *; omega
      have h2 : ((⌈(2 * Bmax) / (1 - P.η ^ 2)⌉ : ℤ) : ℝ) ≤
          |(orbitCoeffPrevA A₀ B₀ zs m'' : ℝ)| := by exact_mod_cast h1
      have h3 := le_trans (Int.le_ceil _) h2
      rw [div_le_iff₀ (by linarith)] at h3; linarith
    have hceil_lt : ((⌈Bmax⌉ : ℤ) : ℝ) < 2 * Bmax := by
      linarith [Int.ceil_lt_add_one Bmax]
    have hstep2 : |(orbitCoeffA A₀ B₀ zs (m'' + 1) : ℝ)| <
        |(orbitCoeffPrevA A₀ B₀ zs m'' : ℝ)| := by
      have haddR : |(orbitCoeffA A₀ B₀ zs (m'' + 1) : ℝ)| ≤
          |(orbitCoeffA A₀ B₀ zs m'' : ℝ)| + ((⌈Bmax⌉ : ℤ) : ℝ) := by
        exact_mod_cast hadd
      linarith
    have hstep2Z : |orbitCoeffA A₀ B₀ zs (m'' + 1)| < |orbitCoeffPrevA A₀ B₀ zs m''| := by
      exact_mod_cast hstep2
    omega
  · have hdisj := Set.not_nonempty_iff_eq_empty.mp hsph_m'
    have hlt := abs_orbitCoeffA_lt_of_disjoint_sphere hα hB₀ hm'_prev
      (hchain.2.2 m' (Finset.mem_Icc.mpr ⟨hm'_pos, Nat.le_of_succ_le hm_le⟩)) hdisj
    omega

/-- Uniform positive lower bound `ρ_star > 0` on all generalized-circle radii `ρ_k` (`k ≤ N`)
across all valid orbit chains for $\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D} \cap
\mathbb{Q}^2$. -/
private lemma exists_pos_radius_bound_of_rat_mem_admissibleSet {p q r s : ℕ}
    (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) :
    ∃ ρ_star > 0,
      ∀ {A₀ : ℤ} {B₀ : GaussianInt} {zs : ℕ → GaussianInt} {N : ℕ},
        B₀ ≠ 0 →
        B₀.norm ≤ (q : ℤ) ^ 2 + (s : ℤ) ^ 2 →
        IsValidOrbitChain ((p : ℝ) / q, (r : ℝ) / s) p q r s
          (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs N →
        ∀ k ≤ N, orbitCoeffPrevA A₀ B₀ zs k ≠ 0 →
          ρ_star ≤ Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
            ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) := by
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  by_cases hrho0 : rhoMin α = 0
  · obtain ⟨P⟩ := exists_boundaryGridParams hq hs hα
    let Bmax : ℝ := (q : ℝ) + s + 1
    have hBmax_pos : 0 < Bmax := by dsimp [Bmax]; positivity
    have hη2_lt1 : P.η ^ 2 < 1 := by nlinarith [P.hη_nonneg, P.hη_lt1]
    let Acut : ℤ := ⌈(2 * Bmax) / (1 - P.η ^ 2)⌉ + ⌈Bmax / (2 * P.δ₀)⌉ + 2 * ⌈Bmax⌉ + 4
    let Acut₁ : ℤ := 6 * Acut + ⌈Bmax⌉ + 1
    let T : ℤ := 6 * Acut₁ + ⌈Bmax⌉ + 2
    have hT_pos : 0 < T := by
      have h1 : 0 ≤ ⌈(2 * Bmax) / (1 - P.η ^ 2)⌉ :=
        Int.ceil_nonneg (div_nonneg (by positivity) (by linarith))
      have h2 : 0 ≤ ⌈Bmax / (2 * P.δ₀)⌉ :=
        Int.ceil_nonneg (div_nonneg hBmax_pos.le (by positivity [P.hδ₀_pos]))
      have h3 : 0 ≤ ⌈Bmax⌉ := Int.ceil_nonneg hBmax_pos.le
      dsimp [T, Acut₁, Acut]; omega
    let ρ_star : ℝ := min P.δ₀ (1 / (2 * (T : ℝ)))
    have hρ_star_pos : 0 < ρ_star := by
      refine lt_min P.hδ₀_pos (one_div_pos.mpr ?_)
      have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
      positivity
    refine ⟨ρ_star, hρ_star_pos, ?_⟩
    intro A₀ B₀ zs N hB₀ hB₀_norm hchain k hk hprev
    have hB0_pos : 0 < ‖(B₀ : ℂ)‖ :=
      norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)
    have hk_le := boundary_prevA_bound hq hs hα P hB₀ hB₀_norm hchain k hk
    have hsq := orbitRadius_sq_eq (A₀ := A₀) (B₀ := B₀) (zs := zs) hprev
    have hpos_rad : 0 < Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) := by
      refine Complex.genCircleRadius_pos (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hprev)) ?_
      have hd := orbitCoeff_real_discriminant A₀ B₀ zs k
      linarith [pow_pos hB0_pos 2]
    have hA_real : |(orbitCoeffPrevA A₀ B₀ zs k : ℝ)| ≤ (T : ℝ) := by
      have hle : |orbitCoeffPrevA A₀ B₀ zs k| ≤ T := by
        dsimp [T, Acut₁, Acut, Bmax] at hk_le ⊢; omega
      exact_mod_cast hle
    have hden_le : 4 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) ^ 2 ≤ 4 * (T : ℝ) ^ 2 := by
      have : (orbitCoeffPrevA A₀ B₀ zs k : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by
        nlinarith [sq_abs (orbitCoeffPrevA A₀ B₀ zs k : ℝ),
          abs_nonneg (orbitCoeffPrevA A₀ B₀ zs k : ℝ)]
      linarith
    have hρ_le_B0 : ρ_star ≤ ‖(B₀ : ℂ)‖ / (2 * (T : ℝ)) := by
      have hB0_ge1 : (1 : ℝ) ≤ ‖(B₀ : ℂ)‖ := by
        have hn1 : (1 : ℤ) ≤ B₀.norm := by
          have h0 : 0 ≤ B₀.norm := Zsqrtd.norm_nonneg (by norm_num) B₀
          have hne0 : B₀.norm ≠ 0 :=
            fun h0' ↦ hB₀ ((Zsqrtd.norm_eq_zero_iff (by norm_num) B₀).mp h0')
          omega
        have hR1 : (1 : ℝ) ≤ ‖(B₀ : ℂ)‖ ^ 2 := by
          rw [HurwitzContFract.norm_toComplex_sq_eq_norm]; exact_mod_cast hn1
        nlinarith [norm_nonneg (B₀ : ℂ)]
      have hT_R : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
      calc ρ_star ≤ 1 / (2 * (T : ℝ)) := min_le_right _ _
        _ ≤ ‖(B₀ : ℂ)‖ / (2 * (T : ℝ)) :=
            div_le_div_of_nonneg_right hB0_ge1 (by positivity)
    have hsq_ge : ρ_star ^ 2 ≤ Complex.genCircleRadius (2 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ))
        ((orbitCoeffB A₀ B₀ zs k : GaussianInt) : ℂ) (2 * (orbitCoeffA A₀ B₀ zs k : ℝ)) ^ 2 := by
      rw [hsq]
      have : (0 : ℝ) < 4 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) ^ 2 := by positivity
      calc ρ_star ^ 2 ≤ (‖(B₀ : ℂ)‖ / (2 * (T : ℝ))) ^ 2 := by nlinarith [hρ_star_pos]
        _ = ‖(B₀ : ℂ)‖ ^ 2 / (4 * (T : ℝ) ^ 2) := by ring
        _ ≤ ‖(B₀ : ℂ)‖ ^ 2 / (4 * (orbitCoeffPrevA A₀ B₀ zs k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) this hden_le
    nlinarith [hρ_star_pos, hpos_rad]
  · have hrho_pos : 0 < rhoMin α := lt_of_le_of_ne (rhoMin_nonneg α) (Ne.symm hrho0)
    refine ⟨rhoMin α, hrho_pos, fun hB₀ _ hchain k hk hprev ↦ ?_⟩
    exact (rhoMin_lt_orbitRadius_le hq hs hα hB₀ hchain hk hprev).1.le

/-- **Uniform coefficient bound on $\mathcal{D} \cap \mathbb{Q}^2$**: for any
$\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D} \cap \mathbb{Q}^2$ with $q, s \neq 0$, there exist
uniform integer bounds $N_{\boldsymbol{\alpha}}, M_{\boldsymbol{\alpha}} \ge 0$ such that
$|A_{n-1}| \le N_{\boldsymbol{\alpha}}$, $|A_n| \le N_{\boldsymbol{\alpha}}$, and
$|\mathrm{Re}\, B_n|, |\mathrm{Im}\, B_n| \le M_{\boldsymbol{\alpha}}$ across every valid
orbit chain $(G_0, \dots, G_N)$. -/
theorem exists_orbitCoeff_bound_of_rat_mem_admissibleSet {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) :
    ∃ (N_α : ℤ) (M_α : ℤ), 0 ≤ N_α ∧ 0 ≤ M_α ∧
      ∀ {A₀ : ℤ} {B₀ : GaussianInt} {zs : ℕ → GaussianInt} {N : ℕ},
        B₀ ≠ 0 →
        B₀.norm ≤ (q : ℤ) ^ 2 + (s : ℤ) ^ 2 →
        IsValidOrbitChain ((p : ℝ) / q, (r : ℝ) / s) p q r s
          (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs N →
        ∀ n ≤ N,
          |orbitCoeffPrevA A₀ B₀ zs n| ≤ N_α ∧
          |orbitCoeffA A₀ B₀ zs n| ≤ N_α ∧
          |(orbitCoeffB A₀ B₀ zs n).re| ≤ M_α ∧
          |(orbitCoeffB A₀ B₀ zs n).im| ≤ M_α := by
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  let Bmax : ℝ := (q : ℝ) + s + 1
  have hBmax_pos : 0 < Bmax := by dsimp [Bmax]; positivity
  obtain ⟨ρ_star, hρ_star_pos, hρ_star_le⟩ :=
    exists_pos_radius_bound_of_rat_mem_admissibleSet hq hs hα
  let N_α : ℤ := ⌈Bmax / (2 * ρ_star)⌉ + 1
  have hN_α_nonneg : 0 ≤ N_α := by
    have := Int.ceil_nonneg (div_nonneg hBmax_pos.le (mul_nonneg zero_le_two hρ_star_pos.le))
    dsimp [N_α]; omega
  let M_α : ℤ := (q : ℤ) ^ 2 + (s : ℤ) ^ 2 + 4 * N_α ^ 2
  have hM_α_nonneg : 0 ≤ M_α := by dsimp [M_α]; positivity
  refine ⟨N_α, M_α, hN_α_nonneg, hM_α_nonneg, ?_⟩
  intro A₀ B₀ zs N hB₀ hB₀_norm hchain n hn
  have hB0_le : ‖(B₀ : ℂ)‖ ≤ Bmax := by
    have hsq : ‖(B₀ : ℂ)‖ ^ 2 ≤ Bmax ^ 2 := by
      rw [HurwitzContFract.norm_toComplex_sq_eq_norm]
      have hR : (B₀.norm : ℝ) ≤ (q : ℝ) ^ 2 + (s : ℝ) ^ 2 := by exact_mod_cast hB₀_norm
      dsimp [Bmax]; nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) s]
    nlinarith
  have hprev_bound : ∀ {zs' : ℕ → GaussianInt} {N' k : ℕ},
      IsValidOrbitChain α p q r s (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs' N' →
      k ≤ N' → |orbitCoeffPrevA A₀ B₀ zs' k| ≤ N_α := by
    intro zs' N' k hchain' hk
    by_cases hp0 : orbitCoeffPrevA A₀ B₀ zs' k = 0
    · rw [hp0, abs_zero]; exact hN_α_nonneg
    · have hrad_ge := hρ_star_le hB₀ hB₀_norm hchain' k hk hp0
      have hsq := orbitRadius_sq_eq (A₀ := A₀) (B₀ := B₀) (zs := zs') hp0
      have hsq_ge : ρ_star ^ 2 ≤ ‖(B₀ : ℂ)‖ ^ 2 / (4 * (orbitCoeffPrevA A₀ B₀ zs' k : ℝ) ^ 2) := by
        rw [← hsq]; nlinarith [hρ_star_pos]
      have hden_pos : 0 < 4 * (orbitCoeffPrevA A₀ B₀ zs' k : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hden_pos] at hsq_ge
      have hmul_le : (2 * ρ_star * |(orbitCoeffPrevA A₀ B₀ zs' k : ℝ)|) ^ 2 ≤ Bmax ^ 2 := by
        calc (2 * ρ_star * |(orbitCoeffPrevA A₀ B₀ zs' k : ℝ)|) ^ 2
            = ρ_star ^ 2 * (4 * (orbitCoeffPrevA A₀ B₀ zs' k : ℝ) ^ 2) := by
              rw [mul_pow, mul_pow, sq_abs]; ring
          _ ≤ ‖(B₀ : ℂ)‖ ^ 2 := hsq_ge
          _ ≤ Bmax ^ 2 := by nlinarith [norm_nonneg (B₀ : ℂ)]
      have hlin : 2 * ρ_star * |(orbitCoeffPrevA A₀ B₀ zs' k : ℝ)| ≤ Bmax := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ρ_star)
          (abs_nonneg (orbitCoeffPrevA A₀ B₀ zs' k : ℝ))]
      have hdiv : |(orbitCoeffPrevA A₀ B₀ zs' k : ℝ)| ≤ Bmax / (2 * ρ_star) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hZ : |orbitCoeffPrevA A₀ B₀ zs' k| ≤ ⌈Bmax / (2 * ρ_star)⌉ := by
        have hR : |(orbitCoeffPrevA A₀ B₀ zs' k : ℝ)| ≤ (⌈Bmax / (2 * ρ_star)⌉ : ℝ) :=
          le_trans hdiv (Int.le_ceil _)
        exact_mod_cast hR
      dsimp [N_α]; omega
  have hprev_n : |orbitCoeffPrevA A₀ B₀ zs n| ≤ N_α := hprev_bound hchain hn
  obtain ⟨z_ext, hz_ext⟩ := exists_one_step_extension (α := α) (A₀ := A₀) hB₀ zs N
  let zs' := Function.update zs N z_ext
  have hrec_eq : ∀ m ≤ N, orbitRecStep A₀ B₀ zs' m = orbitRecStep A₀ B₀ zs m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [orbitRecStep_succ, orbitRecStep_succ]
      simp only [zs', Function.update_of_ne (by omega : r ≠ N)]
      rw [ih (by omega)]
  have hchain' : IsValidOrbitChain α p q r s
      (genCircleM 0 (B₀ : ℂ) (2 * (A₀ : ℝ))) zs' (N + 1) := by
    refine ⟨by omega, hchain.2.1, fun m hm ↦ ?_⟩
    simp only [Finset.mem_Icc] at hm
    by_cases hmN : m ≤ N
    · rw [orbitSetSeq_update_eq m N hmN]
      exact hchain.2.2 m (Finset.mem_Icc.mpr ⟨hm.1, hmN⟩)
    · have hm_eq : m = N + 1 := by omega
      subst hm_eq
      exact hz_ext
  have hA_n : |orbitCoeffA A₀ B₀ zs n| ≤ N_α := by
    have h1 := hprev_bound hchain' (by omega : n + 1 ≤ N + 1)
    rw [orbitCoeffPrevA_succ] at h1
    have heq : orbitCoeffA A₀ B₀ zs' n = orbitCoeffA A₀ B₀ zs n := by
      rw [orbitCoeffA_def, orbitCoeffA_def, hrec_eq n hn]
    rwa [heq] at h1
  have hdisc := orbitCoeff_discriminant A₀ B₀ zs n
  have hnorm_le : (orbitCoeffB A₀ B₀ zs n).norm ≤ M_α := by
    have hprod : orbitCoeffPrevA A₀ B₀ zs n * orbitCoeffA A₀ B₀ zs n ≤ N_α ^ 2 := by
      calc orbitCoeffPrevA A₀ B₀ zs n * orbitCoeffA A₀ B₀ zs n
          ≤ |orbitCoeffPrevA A₀ B₀ zs n * orbitCoeffA A₀ B₀ zs n| := le_abs_self _
        _ = |orbitCoeffPrevA A₀ B₀ zs n| * |orbitCoeffA A₀ B₀ zs n| := abs_mul _ _
        _ ≤ N_α * N_α := mul_le_mul hprev_n hA_n (abs_nonneg _) hN_α_nonneg
        _ = N_α ^ 2 := (sq N_α).symm
    dsimp [M_α]; linarith
  have hre_sq : (orbitCoeffB A₀ B₀ zs n).re ^ 2 ≤ M_α := by
    have hn_def : (orbitCoeffB A₀ B₀ zs n).norm =
        (orbitCoeffB A₀ B₀ zs n).re ^ 2 + (orbitCoeffB A₀ B₀ zs n).im ^ 2 := by
      simp [Zsqrtd.norm_def, sq]
    nlinarith [sq_nonneg (orbitCoeffB A₀ B₀ zs n).im]
  have him_sq : (orbitCoeffB A₀ B₀ zs n).im ^ 2 ≤ M_α := by
    have hn_def : (orbitCoeffB A₀ B₀ zs n).norm =
        (orbitCoeffB A₀ B₀ zs n).re ^ 2 + (orbitCoeffB A₀ B₀ zs n).im ^ 2 := by
      simp [Zsqrtd.norm_def, sq]
    nlinarith [sq_nonneg (orbitCoeffB A₀ B₀ zs n).re]
  refine ⟨hprev_n, hA_n, ?_, ?_⟩
  · rw [abs_le]; constructor <;> nlinarith [hM_α_nonneg]
  · rw [abs_le]; constructor <;> nlinarith [hM_α_nonneg]

/-- Finiteness of the boundary generalized-circle cover for $\boldsymbol{\alpha} = (p/q, r/s) \in
\mathcal{D} \cap \mathbb{Q}^2$: there exists a finite set $\mathcal{F}$ of generalized circles
containing $\bigcup_{j=0}^\infty T_{\boldsymbol{\alpha}}^j(\partial U_{\boldsymbol{\alpha}})$. -/
theorem exists_finset_genCircle_cover_orbitFrontier {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) :
    ∃ ℱ : Finset (Set ℂ),
      (∀ G ∈ ℱ, Complex.IsGeneralizedCircle G) ∧
      (⋃ j : ℕ, (alphaGaussMap ((p : ℝ) / q, (r : ℝ) / s))^[j] ''
        frontier (alphaSquare ((p : ℝ) / q, (r : ℝ) / s))) ⊆
        ⋃ G ∈ ℱ, G := by
  classical
  let α : ℝ × ℝ := ((p : ℝ) / q, (r : ℝ) / s)
  obtain ⟨N_α, M_α, hN_α, hM_α, hbound⟩ :=
    exists_orbitCoeff_bound_of_rat_mem_admissibleSet hq hs hα
  let params : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-N_α) N_α ×ˢ Finset.Icc (-M_α) M_α ×ˢ
      Finset.Icc (-M_α) M_α ×ˢ Finset.Icc (-N_α) N_α).filter
      (fun t ↦ (2 * (t.1 : ℝ)) * (2 * (t.2.2.2 : ℝ)) <
        ‖((⟨t.2.1, t.2.2.1⟩ : GaussianInt) : ℂ)‖ ^ 2)
  let ℱ : Finset (Set ℂ) :=
    params.image (fun t ↦ genCircleM (2 * (t.1 : ℝ))
      ((⟨t.2.1, t.2.2.1⟩ : GaussianInt) : ℂ) (2 * (t.2.2.2 : ℝ)))
  refine ⟨ℱ, ?_, ?_⟩
  · intro G hG
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hG
    exact Complex.isGeneralizedCircle_genCircle (Finset.mem_filter.mp ht).2
  · intro w hw
    have horb := orbitFrontier_subset_iUnion_isOrbitGenCircle hq hs hα hw
    obtain ⟨G, ⟨G₀, zs, N, hchain, rfl⟩, hwG⟩ := Set.mem_iUnion₂.mp horb
    obtain ⟨A₀, B₀, hB₀, hB₀_norm, hG₀_eq⟩ :=
      exists_bounded_initial_params hq hs hchain.2.1
    rw [hG₀_eq] at hchain hwG
    obtain ⟨hprev_b, hA_b, hBre_b, hBim_b⟩ :=
      hbound hB₀ hB₀_norm hchain (N - 1) (Nat.sub_le N 1)
    let t : ℤ × ℤ × ℤ × ℤ :=
      (orbitCoeffPrevA A₀ B₀ zs (N - 1),
       (orbitCoeffB A₀ B₀ zs (N - 1)).re,
       (orbitCoeffB A₀ B₀ zs (N - 1)).im,
       orbitCoeffA A₀ B₀ zs (N - 1))
    have ht_disc : (2 * (t.1 : ℝ)) * (2 * (t.2.2.2 : ℝ)) <
        ‖((⟨t.2.1, t.2.2.1⟩ : GaussianInt) : ℂ)‖ ^ 2 := by
      have hd := orbitCoeff_real_discriminant A₀ B₀ zs (N - 1)
      have hB0_pos : 0 < ‖(B₀ : ℂ)‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (GaussianInt.toComplex_eq_zero.not.mpr hB₀)) 2
      have hBeq : (⟨t.2.1, t.2.2.1⟩ : GaussianInt) = orbitCoeffB A₀ B₀ zs (N - 1) := by
        ext <;> rfl
      dsimp [t] at *
      rw [hBeq]
      linarith
    have ht_mem : t ∈ params := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hprev_b),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hBre_b),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hBim_b),
            Finset.mem_Icc.mpr (abs_le.mp hA_b)⟩⟩⟩, ht_disc⟩
    have hBeq : (⟨t.2.1, t.2.2.1⟩ : GaussianInt) = orbitCoeffB A₀ B₀ zs (N - 1) := by
      ext <;> rfl
    refine Set.mem_iUnion₂.mpr ⟨genCircleM (2 * (t.1 : ℝ))
      ((⟨t.2.1, t.2.2.1⟩ : GaussianInt) : ℂ) (2 * (t.2.2.2 : ℝ)),
      Finset.mem_image.mpr ⟨t, ht_mem, rfl⟩, ?_⟩
    rw [hBeq]
    exact orbitSetSeq_subset_genCircleM A₀ B₀ zs (N - 1) hwG

/-- **Main Theorem (Theorem 3.1, part 1)**: for every $p, q, r, s \in \mathbb{N}$ ($q, s \neq 0$)
with $\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D}$, the map $T_{\boldsymbol{\alpha}}$ admits a
finite partition. -/
theorem exists_isFinitePartition_of_rat_mem_admissibleSet {p q r s : ℕ} (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) :
    ∃ Ps : Finset (Set ℂ),
      AlphaHurwitzContFract.IsFinitePartition ((p : ℝ) / q, (r : ℝ) / s) Ps := by
  obtain ⟨ℱ, hℱ, hsub⟩ := exists_finset_genCircle_cover_orbitFrontier hq hs hα
  exact exists_isFinitePartition_of_orbit_subset hℱ hsub

/-- **Main Theorem (Theorem 3.1, part 2)**: for every $p, q, r, s \in \mathbb{N}$ ($q, s \neq 0$)
with $\boldsymbol{\alpha} = (p/q, r/s) \in \mathcal{D}$, the $(p/q, r/s)$-Hurwitz algorithm
satisfies the finite range condition. -/
theorem satisfiesFiniteRangeCondition_of_rat_mem_admissibleSet {p q r s : ℕ}
    (hq : q ≠ 0) (hs : s ≠ 0)
    (hα : ((p : ℝ) / q, (r : ℝ) / s) ∈ admissibleDomain) :
    SatisfiesFiniteRangeCondition ((p : ℝ) / q, (r : ℝ) / s) :=
  (exists_isFinitePartition_iff_satisfiesFiniteRangeCondition _).mp
    (exists_isFinitePartition_of_rat_mem_admissibleSet hq hs hα)

end Papers.arxiv_2406_18689
