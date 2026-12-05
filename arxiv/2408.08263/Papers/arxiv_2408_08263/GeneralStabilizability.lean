/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Fabio Pasqualetti, Danielle S.
   Bassett, Marcel van Gerven, "Vibrational Control of Complex Networks", arXiv:2408.08263v2,
   https://arxiv.org/abs/2408.08263v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2408_08263.ClusterDesign

import Mathlib.Data.Nat.Nth

/-!
# General Vibrational Stabilizability and Control Design Algorithm (Section VI.A)

Formalization of Section VI.A and Appendix D of *Vibrational Control of Complex Networks*
(`arXiv:2408.08263v2`):

1. **Vertex-disjoint cluster composition (`realizesAveragedMatrix_of_vertexDisjoint_designs`,
   `realizesAveragedMatrix_of_vertexDisjoint_banded_designs`)**:
   combining cluster designs supported on vertex-disjoint driver sets with positive inter-cluster
   distinct (or banded) frequencies realizes the sum of cluster perturbations.
2. **Repaired Theorem 3 (`theorem_stabilizability_general_repaired`)**:
   if `A + ∑ p, Δ^{(p)}` is Hurwitz stable, each `Δ^{(p)}` satisfies `con_single`, `muti_dir`,
   or repaired `muti_indir`, and the corresponding driver sets are **vertex-disjoint**, then `A` is
   vibrationally stabilizable.
3. **Algorithm 1 (`algorithm_vibrational_control_design`)**:
   explicit vibrational control design with pairwise **incommensurable** inter-cluster frequencies
   (`Irrational (freq a₁ b₁ / freq a₂ b₂)` across distinct clusters) and an explicit stabilization
   threshold `ε₀ > 0` (`Remark 2`).

## Source correspondence

- `main.tex:624–652` (Section VI.A, Theorem 3 `\label{stabilizability_general}`, Algorithm 1
  `\label{control:placement}`) and `main.tex:968–992` (Appendix D).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 3).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2408_08263

section GeneralStabilizability

variable {n : ℕ}

/-- Given vertex-disjoint driver sets `drv p` with cluster designs `(up p, freqp p, Abarp p)`
whose frequencies are positive and pairwise distinct across distinct clusters and each lacking
two-step driver chains, combining them yields explicit amplitudes `U` and frequencies `freq`
supported on `⋃ p, drv p` whose sinusoidal vibration `mkSinMatrix U freq` realizes the sum of the
cluster perturbations. -/
theorem realizesAveragedMatrix_of_vertexDisjoint_designs {r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {drv : Fin r → Set (Fin n × Fin n)}
    {up freqp Abarp : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hdisj : IsVertexDisjointDriverSets drv)
    (hAsupp : ∀ p a b, (b, a) ∈ drv p → (networkDigraph A).Adj b a ∧ A a b ≠ 0)
    (hUsupp : ∀ p a b, (b, a) ∉ drv p → up p a b = 0)
    (hfreq_pos : ∀ p a b, 0 < freqp p a b)
    (hfreq_disj : ∀ p q x₁ y₁ x₂ y₂,
      (y₁, x₁) ∈ drv p → (y₂, x₂) ∈ drv q → p ≠ q → freqp p x₁ y₁ ≠ freqp q x₂ y₂)
    (hno2p : ∀ p, ∀ e₁ ∈ drv p, ∀ e₂ ∈ drv p, e₁.1 ≠ e₂.2)
    (hsum_p : ∀ p a b, Abarp p a b = clusterAveragedMatrix A (up p) (freqp p) (drv p) a b) :
    ∃ (U freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, 0 < freq a b) ∧
      (∀ a b, (¬ ∃ p : Fin r, (b, a) ∈ drv p) → U a b = 0) ∧
      (∀ p a b, (b, a) ∈ drv p → U a b = up p a b ∧ freq a b = freqp p a b) ∧
      IsAdmissibleVibration A (mkSinMatrix U freq) ∧
      RealizesAveragedMatrix A (mkSinMatrix U freq)
        (Matrix.of fun a b ↦ A a b + ∑ p : Fin r, (Abarp p a b - A a b)) := by
  classical
  let S : Set (Fin n × Fin n) := {e | ∃ p : Fin r, (e.2, e.1) ∈ drv p}
  have hdrv_disj : ∀ {p q : Fin r} {e₁ e₂}, e₁ ∈ drv p → e₂ ∈ drv q → p ≠ q →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
    intro p q e₁ e₂ h1 h2 hpq
    have hd := hdisj hpq
    have h1a : e₁.1 ∈ edgeVertices (drv p) := ⟨e₁.2, Or.inr h1⟩
    have h1b : e₁.2 ∈ edgeVertices (drv p) := ⟨e₁.1, Or.inl h1⟩
    have h2a : e₂.1 ∈ edgeVertices (drv q) := ⟨e₂.2, Or.inr h2⟩
    have h2b : e₂.2 ∈ edgeVertices (drv q) := ⟨e₂.1, Or.inl h2⟩
    exact ⟨fun h ↦ hd.notMem_of_mem_left h1a (h ▸ h2a),
      fun h ↦ hd.notMem_of_mem_left h1a (h ▸ h2b),
      fun h ↦ hd.notMem_of_mem_left h1b (h ▸ h2a),
      fun h ↦ hd.notMem_of_mem_left h1b (h ▸ h2b)⟩
  have huniq_p : ∀ {a b} {p q : Fin r}, (b, a) ∈ drv p → (b, a) ∈ drv q → p = q := by
    intro a b p q hp hq
    by_contra hpq
    exact (hdrv_disj hp hq hpq).1 rfl
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ ∑ p : Fin r, up p a b
  let freq : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦
    if h : ∃ p : Fin r, (b, a) ∈ drv p then freqp h.choose a b else 1
  have hA_supp : ∀ e ∈ S, A e.1 e.2 ≠ 0 := by
    rintro ⟨a, b⟩ ⟨p, hp⟩
    exact (hAsupp p a b hp).2
  have hU_supp : ∀ a b, (a, b) ∉ S → U a b = 0 := by
    intro a b hab
    simp only [U, Matrix.of_apply]
    refine Finset.sum_eq_zero fun p _ ↦ hUsupp p a b fun hp ↦ hab ⟨p, hp⟩
  have hβ_pos : ∀ a b, 0 < freq a b := by
    intro a b
    dsimp only [freq, Matrix.of_apply]
    split_ifs with h
    · exact hfreq_pos h.choose a b
    · exact one_pos
  have hno2 : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.2 ≠ e₂.1 := by
    rintro ⟨a₁, b₁⟩ ⟨p, hp⟩ ⟨a₂, b₂⟩ ⟨q, hq⟩ heq
    by_cases hpq : p = q
    · rw [hpq] at hp
      exact (hno2p q (b₁, a₁) hp (b₂, a₂) hq) heq
    · exact (hdrv_disj hp hq hpq).2.1 heq
  obtain ⟨hVad, hreal⟩ :=
    realizesAveragedMatrix_of_no_two_step (A := A) (U := U) (β := freq) (S := S)
      hA_supp hU_supp hβ_pos hno2
  have hfreq_eq : ∀ {p x y}, (y, x) ∈ drv p → freq x y = freqp p x y := by
    intro p x y hxy
    have hex : ∃ q : Fin r, (y, x) ∈ drv q := ⟨p, hxy⟩
    simp only [freq, Matrix.of_apply, hex, ↓reduceDIte]
    rw [huniq_p hex.choose_spec hxy]
  have hU_eq : ∀ {p x y}, (y, x) ∈ drv p → U x y = up p x y := by
    intro p x y hxy
    simp only [U, Matrix.of_apply]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ hUsupp q x y fun hq ↦
      hqp (huniq_p hq hxy)) (by simp)]
  refine ⟨U, freq, hβ_pos, fun a b hnot ↦ hU_supp a b hnot,
    fun p a b hmem ↦ ⟨hU_eq hmem, hfreq_eq hmem⟩, hVad, ?_⟩
  have hAbar_eq : sinusoidalAveragedMatrix A U freq S =
      Matrix.of fun a b ↦ A a b + ∑ p : Fin r, (Abarp p a b - A a b) := by
    ext a b
    have hfreq_same_p : ∀ {p q x₁ y₁ x₂ y₂}, (y₁, x₁) ∈ drv p → (y₂, x₂) ∈ drv q →
        freq x₁ y₁ = freq x₂ y₂ → p = q := by
      intro p q x₁ y₁ x₂ y₂ h1 h2 heq
      rw [hfreq_eq h1, hfreq_eq h2] at heq
      by_contra hpq
      exact hfreq_disj p q x₁ y₁ x₂ y₂ h1 h2 hpq heq
    have hterm_sum : ∀ c d : Fin n,
        (@ite ℝ ((a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b) (Classical.propDecidable _)
          ((U a c / freq a c) * A c d * (U d b / freq d b)) 0) =
        ∑ p : Fin r,
          @ite ℝ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b)
            (Classical.propDecidable _)
            ((up p a c / freqp p a c) * A c d * (up p d b / freqp p d b)) 0 := by
      intro c d
      by_cases hcond : (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b
      · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, heq⟩ := hcond
        have hpq : p = q := hfreq_same_p hp hq heq
        rw [← hpq] at hq
        have hcond' : (a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b := ⟨⟨p, hp⟩, ⟨p, hq⟩, heq⟩
        have heq' : freqp p a c = freqp p d b := by rwa [← hfreq_eq hp, ← hfreq_eq hq]
        simp only [hcond']
        rw [Finset.sum_eq_single p (fun s _ hsp ↦ by
          have hnot : ¬ ((c, a) ∈ drv s ∧ (b, d) ∈ drv s ∧ freqp s a c = freqp s d b) :=
            fun hs ↦ hsp (huniq_p hs.1 hp)
          simp only [hnot, ↓reduceIte]) (by simp)]
        simp only [hp, hq, heq', hU_eq hp, hU_eq hq, hfreq_eq hq]
      · simp only [hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hcp : (c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b
        · exfalso; apply hcond
          refine ⟨⟨p, hcp.1⟩, ⟨p, hcp.2.1⟩, ?_⟩
          rw [hfreq_eq hcp.1, hfreq_eq hcp.2.1, hcp.2.2]
        · simp only [hcp, ↓reduceIte]
    have hsplit : (-(1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n,
        @ite ℝ ((a, c) ∈ S ∧ (d, b) ∈ S ∧ freq a c = freq d b) (Classical.propDecidable _)
          ((U a c / freq a c) * A c d * (U d b / freq d b)) 0) =
        ∑ p : Fin r, (Abarp p a b - A a b) := by
      simp_rw [hterm_sum]
      have hcomm : (∑ c : Fin n, ∑ d : Fin n, ∑ p : Fin r,
            @ite ℝ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b)
              (Classical.propDecidable _)
              ((up p a c / freqp p a c) * A c d * (up p d b / freqp p d b)) 0) =
          ∑ p : Fin r, ∑ c : Fin n, ∑ d : Fin n,
            @ite ℝ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b)
              (Classical.propDecidable _)
              ((up p a c / freqp p a c) * A c d * (up p d b / freqp p d b)) 0 := by
        calc (∑ c : Fin n, ∑ d : Fin n, ∑ p : Fin r,
                @ite ℝ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b)
                  (Classical.propDecidable _)
                  ((up p a c / freqp p a c) * A c d * (up p d b / freqp p d b)) 0)
            = ∑ c : Fin n, ∑ p : Fin r, ∑ d : Fin n,
                @ite ℝ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b)
                  (Classical.propDecidable _)
                  ((up p a c / freqp p a c) * A c d * (up p d b / freqp p d b)) 0 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ p : Fin r, ∑ c : Fin n, ∑ d : Fin n,
                @ite ℝ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b)
                  (Classical.propDecidable _)
                  ((up p a c / freqp p a c) * A c d * (up p d b / freqp p d b)) 0 :=
              Finset.sum_comm
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hsum_p p a b, clusterAveragedMatrix_apply]
      ring
    simp only [sinusoidalAveragedMatrix_apply, Matrix.of_apply]
    rw [show ∀ T : ℝ, A a b - 1 / 2 * T = A a b + -(1 / 2 : ℝ) * T from fun _ ↦ by ring]
    congr 1
    convert hsplit
  rwa [← hAbar_eq]

/-- Specialization of `realizesAveragedMatrix_of_vertexDisjoint_designs` for integer-banded
cluster frequencies `[(p + 1)(n^2 + 1), (p + 1)(n^2 + 1) + n^2 + 1)`. -/
theorem realizesAveragedMatrix_of_vertexDisjoint_banded_designs {r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {drv : Fin r → Set (Fin n × Fin n)}
    {up freqp Abarp : Fin r → Matrix (Fin n) (Fin n) ℝ}
    (hdisj : IsVertexDisjointDriverSets drv)
    (hAsupp : ∀ p a b, (b, a) ∈ drv p → (networkDigraph A).Adj b a ∧ A a b ≠ 0)
    (hUsupp : ∀ p a b, (b, a) ∉ drv p → up p a b = 0)
    (hfreq_bnd : ∀ p a b, ∃ k : ℕ, (p.1 + 1) * (n * n + 1) ≤ k ∧
      k < (p.1 + 1) * (n * n + 1) + n * n + 1 ∧ freqp p a b = (k : ℝ))
    (hno2p : ∀ p, ∀ e₁ ∈ drv p, ∀ e₂ ∈ drv p, e₁.1 ≠ e₂.2)
    (hsum_p : ∀ p a b, Abarp p a b = clusterAveragedMatrix A (up p) (freqp p) (drv p) a b) :
    ∃ V : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsAdmissibleVibration A V ∧
      RealizesAveragedMatrix A V
        (Matrix.of fun a b ↦ A a b + ∑ p : Fin r, (Abarp p a b - A a b)) := by
  have hfreq_pos : ∀ p a b, 0 < freqp p a b := by
    intro p a b
    obtain ⟨k, hk1, _, hkeq⟩ := hfreq_bnd p a b
    rw [hkeq]
    exact_mod_cast lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hk1
  have hfreq_disj : ∀ p q x₁ y₁ x₂ y₂,
      (y₁, x₁) ∈ drv p → (y₂, x₂) ∈ drv q → p ≠ q → freqp p x₁ y₁ ≠ freqp q x₂ y₂ := by
    intro p q x₁ y₁ x₂ y₂ _ _ hpq heq
    obtain ⟨k₁, hk1_lo, hk1_hi, hk1_eq⟩ := hfreq_bnd p x₁ y₁
    obtain ⟨k₂, hk2_lo, hk2_hi, hk2_eq⟩ := hfreq_bnd q x₂ y₂
    rw [hk1_eq, hk2_eq, Nat.cast_inj] at heq
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
    · have hle : (p.1 + 1) * (n * n + 1) + n * n + 1 ≤ (q.1 + 1) * (n * n + 1) := by
        have : p.1 + 1 ≤ q.1 := hlt
        nlinarith
      omega
    · have hle : (q.1 + 1) * (n * n + 1) + n * n + 1 ≤ (p.1 + 1) * (n * n + 1) := by
        have : q.1 + 1 ≤ p.1 := hgt
        nlinarith
      omega
  obtain ⟨U, freq, _, _, _, hVad, hreal⟩ :=
    realizesAveragedMatrix_of_vertexDisjoint_designs hdisj hAsupp hUsupp hfreq_pos hfreq_disj hno2p
      hsum_p
  exact ⟨mkSinMatrix U freq, hVad, hreal⟩

/-- **Repaired general vibrational stabilizability**:
If `A + ∑ p, Δp p` is Hurwitz stable, each cluster `(Δp p, drv p)` satisfies `con_single`,
`muti_dir`, or repaired `muti_indir`, and the driver sets `drv` are **vertex-disjoint**
(`IsVertexDisjointDriverSets drv`), then `A` is vibrationally stabilizable. -/
theorem theorem_stabilizability_general_repaired {r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Δp : Fin r → Matrix (Fin n) (Fin n) ℝ} {drv : Fin r → Set (Fin n × Fin n)}
    (hHur : (A + ∑ p : Fin r, Δp p).IsHurwitzStable)
    (hclust : ∀ p : Fin r, IsClusterRealizable A (Δp p) (drv p))
    (hdisj : IsVertexDisjointDriverSets drv) :
    IsVibrationallyStabilizable A := by
  classical
  have hdes : ∀ p : Fin r, ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ drv p → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ drv p → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, (p.1 + 1) * (n * n + 1) ≤ k ∧
        k < (p.1 + 1) * (n * n + 1) + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ drv p, ∀ e₂ ∈ drv p, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δp p a b ≠ 0 → a ∈ edgeVertices (drv p) ∧ b ∈ edgeVertices (drv p)) ∧
      (∀ a b, clusterAveragedMatrix A u freq (drv p) a b = A a b + Δp p a b) := fun p ↦
    exists_sinusoidal_design_of_isClusterRealizable (hclust p) ((p.1 + 1) * (n * n + 1))
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  choose up freqp hAsupp hUsupp hfreq_bnd hno2p _ hsum_p using hdes
  let Abarp : Fin r → Matrix (Fin n) (Fin n) ℝ := fun p ↦ A + Δp p
  obtain ⟨V, hVad, hreal⟩ :=
    realizesAveragedMatrix_of_vertexDisjoint_banded_designs (Abarp := Abarp) hdisj hAsupp hUsupp
      hfreq_bnd hno2p (fun p a b ↦ (hsum_p p a b).symm)
  have hsum_eq : (Matrix.of fun a b ↦ A a b + ∑ p : Fin r, (Abarp p a b - A a b)) =
      A + ∑ p : Fin r, Δp p := by
    ext a b; simp [Abarp, Matrix.sum_apply]
  rw [hsum_eq] at hreal
  exact hreal.isVibrationallyStabilizable_of_isHurwitzStable hVad hHur

private lemma irrational_sqrt_prime_div_sqrt_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : Irrational (Real.sqrt p / Real.sqrt q) := by
  have hnsq : ¬ IsSquare (p * q) := by
    rintro ⟨m, hm⟩
    have hpm : p ∣ m * m := ⟨q, hm.symm⟩
    obtain ⟨k, rfl⟩ := (hp.dvd_mul.mp hpm).elim id id
    have hqeq : q = p * (k * k) := mul_left_cancel₀ hp.ne_zero (by linear_combination hm)
    rcases hq.eq_one_or_self_of_dvd p ⟨k * k, hqeq⟩ with h1 | hsame
    · exact hp.ne_one h1
    · exact hne hsame
  have hirr : Irrational (Real.sqrt ((p * q : ℕ) : ℝ)) := irrational_sqrt_natCast_iff.mpr hnsq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hsqpos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have heq : Real.sqrt p / Real.sqrt q =
      ((1 / (q : ℚ) : ℚ) : ℝ) * Real.sqrt ((p * q : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast]
    field_simp [hsqpos.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg q)]
  rw [heq]
  exact hirr.ratCast_mul (one_div_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero))

/-- **Algorithm 1 (Vibrational Control Design)**:
Given a stabilizing cluster decomposition `(Δp, drv)` satisfying the repaired conditions of
Theorem 3 (`theorem_stabilizability_general_repaired`), explicit cluster-supported sinusoidal
amplitudes `U` and positive frequencies `freq` can be constructed so that:
1. `U` vanishes outside the union of the driver sets `⋃ p, {(i, j) | (j, i) ∈ drv p}`;
2. frequencies assigned to driver edges in distinct clusters `p ≠ q` are pairwise
   **incommensurable** (`Irrational (freq a₁ b₁ / freq a₂ b₂)`);
3. `mkSinMatrix U freq` is an admissible vibration realizing `A + ∑ p, Δp p`;
4. there exists a frequency-scaling threshold `ε₀ > 0` (`Remark 2`) such that for every
   `ε ∈ (0, ε₀)`, `W(t) = ε⁻¹ • mkSinMatrix U freq (t / ε)` is an admissible vibrational control
   yielding uniform exponential and uniform asymptotic stabilization of `A`. -/
theorem algorithm_vibrational_control_design {r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Δp : Fin r → Matrix (Fin n) (Fin n) ℝ} {drv : Fin r → Set (Fin n × Fin n)}
    (hHur : (A + ∑ p : Fin r, Δp p).IsHurwitzStable)
    (hclust : ∀ p : Fin r, IsClusterRealizable A (Δp p) (drv p))
    (hdisj : IsVertexDisjointDriverSets drv) :
    ∃ (U freq : Matrix (Fin n) (Fin n) ℝ) (ε₀ : ℝ),
      0 < ε₀ ∧
      (∀ a b, 0 < freq a b) ∧
      (∀ a b, (¬ ∃ p : Fin r, (b, a) ∈ drv p) → U a b = 0) ∧
      (∀ p q : Fin r, p ≠ q → ∀ a₁ b₁ a₂ b₂,
        (b₁, a₁) ∈ drv p → (b₂, a₂) ∈ drv q →
        Irrational (freq a₁ b₁ / freq a₂ b₂)) ∧
      IsAdmissibleVibration A (mkSinMatrix U freq) ∧
      RealizesAveragedMatrix A (mkSinMatrix U freq) (A + ∑ p : Fin r, Δp p) ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        IsVibrationalControl A (fun t ↦ ε⁻¹ • mkSinMatrix U freq (t / ε)) ∧
        IsExponentiallyStabilized A (fun t ↦ ε⁻¹ • mkSinMatrix U freq (t / ε)) ∧
        IsAsymptoticallyStabilized A (fun t ↦ ε⁻¹ • mkSinMatrix U freq (t / ε)) := by
  classical
  have hdes : ∀ p : Fin r, ∃ (u freq : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, (b, a) ∈ drv p → (networkDigraph A).Adj b a ∧ A a b ≠ 0) ∧
      (∀ a b, (b, a) ∉ drv p → u a b = 0) ∧
      (∀ a b, ∃ k : ℕ, 1 ≤ k ∧ k < 1 + n * n + 1 ∧ freq a b = (k : ℝ)) ∧
      (∀ e₁ ∈ drv p, ∀ e₂ ∈ drv p, e₁.1 ≠ e₂.2) ∧
      (∀ a b, Δp p a b ≠ 0 → a ∈ edgeVertices (drv p) ∧ b ∈ edgeVertices (drv p)) ∧
      (∀ a b, clusterAveragedMatrix A u freq (drv p) a b = A a b + Δp p a b) := fun p ↦
    exists_sinusoidal_design_of_isClusterRealizable (hclust p) 1 one_pos
  choose u0 f0 hAsupp hUsupp0 hf0_nat hno2p _ hsum0 using hdes
  let lam : Fin r → ℝ := fun p ↦ Real.sqrt (Nat.nth Nat.Prime p.1)
  have hlam_pos : ∀ p : Fin r, 0 < lam p := fun p ↦ by
    have hp : (Nat.nth Nat.Prime p.1).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime p.1
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
  let up : Fin r → Matrix (Fin n) (Fin n) ℝ := fun p ↦ lam p • u0 p
  let freqp : Fin r → Matrix (Fin n) (Fin n) ℝ := fun p ↦ lam p • f0 p
  have hUsupp : ∀ p a b, (b, a) ∉ drv p → up p a b = 0 := fun p a b hab ↦ by
    simp [up, hUsupp0 p a b hab]
  have hfreq_pos : ∀ p a b, 0 < freqp p a b := by
    intro p a b
    obtain ⟨k, hk1, _, hkeq⟩ := hf0_nat p a b
    simp only [freqp, Matrix.smul_apply, smul_eq_mul, hkeq]
    exact mul_pos (hlam_pos p) (Nat.cast_pos.mpr (by omega))
  have hfreq_irr : ∀ p q : Fin r, p ≠ q → ∀ a₁ b₁ a₂ b₂,
      Irrational (freqp p a₁ b₁ / freqp q a₂ b₂) := by
    intro p q hpq a₁ b₁ a₂ b₂
    have hp_prime : (Nat.nth Nat.Prime p.1).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime p.1
    have hq_prime : (Nat.nth Nat.Prime q.1).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime q.1
    have hprime_ne : Nat.nth Nat.Prime p.1 ≠ Nat.nth Nat.Prime q.1 := fun h ↦
      hpq (Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h))
    have hirr := irrational_sqrt_prime_div_sqrt_prime hp_prime hq_prime hprime_ne
    obtain ⟨k₁, hk1, _, hk1eq⟩ := hf0_nat p a₁ b₁
    obtain ⟨k₂, hk2, _, hk2eq⟩ := hf0_nat q a₂ b₂
    have hrat_ne : ((k₁ : ℚ) / (k₂ : ℚ) : ℚ) ≠ 0 := by positivity
    have hratio_eq : freqp p a₁ b₁ / freqp q a₂ b₂ =
        (Real.sqrt (Nat.nth Nat.Prime p.1) / Real.sqrt (Nat.nth Nat.Prime q.1)) *
          (((k₁ : ℚ) / (k₂ : ℚ) : ℚ) : ℝ) := by
      simp only [freqp, Matrix.smul_apply, smul_eq_mul, lam, hk1eq, hk2eq, Rat.cast_div,
        Rat.cast_natCast]
      ring
    rw [hratio_eq]
    exact hirr.mul_ratCast hrat_ne
  have hfreq_disj : ∀ p q x₁ y₁ x₂ y₂,
      (y₁, x₁) ∈ drv p → (y₂, x₂) ∈ drv q → p ≠ q → freqp p x₁ y₁ ≠ freqp q x₂ y₂ := by
    intro p q x₁ y₁ x₂ y₂ _ _ hpq heq
    have hirr := hfreq_irr p q hpq x₁ y₁ x₂ y₂
    have hpos := hfreq_pos q x₂ y₂
    rw [heq, div_self hpos.ne'] at hirr
    exact hirr ⟨1, by simp⟩
  have hsum_p : ∀ p a b, (A + Δp p) a b =
      clusterAveragedMatrix A (up p) (freqp p) (drv p) a b := by
    intro p a b
    rw [Matrix.add_apply, ← hsum0 p a b, clusterAveragedMatrix_apply, clusterAveragedMatrix_apply]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hlam_ne : lam p ≠ 0 := (hlam_pos p).ne'
    have hfeq : (freqp p a c = freqp p d b) ↔ (f0 p a c = f0 p d b) := by
      simp only [freqp, Matrix.smul_apply, smul_eq_mul]
      exact mul_right_injective₀ hlam_ne |>.eq_iff
    by_cases hc : (c, a) ∈ drv p ∧ (b, d) ∈ drv p
    · by_cases hf : f0 p a c = f0 p d b
      · have hf' : freqp p a c = freqp p d b := hfeq.mpr hf
        simp only [hc.1, hc.2, hf, hf', and_self, ↓reduceIte, up, freqp, Matrix.smul_apply,
          smul_eq_mul]
        field_simp [hlam_ne]
      · have hf' : freqp p a c ≠ freqp p d b := fun h ↦ hf (hfeq.mp h)
        simp only [hc.1, hc.2, hf, hf', and_false, ↓reduceIte]
    · have hc1 : ¬ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ f0 p a c = f0 p d b) :=
        fun h ↦ hc ⟨h.1, h.2.1⟩
      have hc2 : ¬ ((c, a) ∈ drv p ∧ (b, d) ∈ drv p ∧ freqp p a c = freqp p d b) :=
        fun h ↦ hc ⟨h.1, h.2.1⟩
      simp only [hc1, hc2, ↓reduceIte]
  obtain ⟨U, freq, hfreq_pos_out, hUsupp_out, hmatch, hVad, hreal⟩ :=
    realizesAveragedMatrix_of_vertexDisjoint_designs (Abarp := fun p ↦ A + Δp p)
      hdisj hAsupp hUsupp hfreq_pos hfreq_disj hno2p hsum_p
  have hsum_eq : (Matrix.of fun a b ↦ A a b + ∑ p : Fin r, ((A + Δp p) a b - A a b)) =
      A + ∑ p : Fin r, Δp p := by
    ext a b; simp [Matrix.sum_apply]
  rw [hsum_eq] at hreal
  obtain ⟨ε₀, hε₀, hexp⟩ := hreal.isExponentiallyStabilized_of_isHurwitzStable hHur
  refine ⟨U, freq, ε₀, hε₀, hfreq_pos_out, hUsupp_out, ?_, hVad, hreal, ?_⟩
  · intro p q hpq a₁ b₁ a₂ b₂ h1 h2
    rw [(hmatch p a₁ b₁ h1).2, (hmatch q a₂ b₂ h2).2]
    exact hfreq_irr p q hpq a₁ b₁ a₂ b₂
  · intro ε hε
    have hexp_ε := hexp ε hε
    exact ⟨isVibrationalControl_rescaled hVad hε.1, hexp_ε, hexp_ε.isAsymptoticallyStabilized⟩

end GeneralStabilizability

end Papers.arxiv_2408_08263
