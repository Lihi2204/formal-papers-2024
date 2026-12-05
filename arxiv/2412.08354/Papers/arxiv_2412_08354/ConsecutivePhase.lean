module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08354.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Papers.arxiv_2412_08354.SingularityBounds
import Papers.arxiv_2412_08354.StationaryPhase

/-!
# Consecutive Stationary Phase Formula, Rationality, and Perturbation Invariance

Consecutive stationary-phase expansion, rationality on residue preimages (Lemma
`first-important`), perturbation invariance under `π^β g` (Proposition `ezlemma` and Corollary
`second-important`), and unit-locus specializations for Section 4 from Section 2.2 of Quy Thuong
Lê and Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani type
functions* (`arXiv:2412.08354`).

## Main declarations

* `Papers.arxiv_2412_08354.iterSingularSet_finite`
* `Papers.arxiv_2412_08354.igusaZetaSet_iter_expansion`
* `Papers.arxiv_2412_08354.igusaZetaSet_consecutive_stationary_phase`
* `Papers.arxiv_2412_08354.igusaZetaSet_preimageResidue_eq_ratPoly_div`
* `Papers.arxiv_2412_08354.igusaZetaSet_eq_of_add_pow_mul`
* `Papers.arxiv_2412_08354.igusaZetaSet_eq_of_add_pow_mul_of_no_critical`
* `Papers.arxiv_2412_08354.igusaZetaRegion_singleton_zero_ratPoly_div`
* `Papers.arxiv_2412_08354.igusaZetaRegion_singleton_zero_thomSebastiani_ratPoly_div`
* `Papers.arxiv_2412_08354.igusaZetaRegion_singleton_zero_perturbation`
* `Papers.arxiv_2412_08354.igusaZetaRegion_prodRegion_zero_perturbation_left`
* `Papers.arxiv_2412_08354.igusaZetaRegion_prodRegion_zero_perturbation_right`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 2.2 (L219--231): `iterSingularSet_finite`, `igusaZetaSet_iter_expansion`,
    `igusaZetaSet_consecutive_stationary_phase` (equation `\ref{expansion}`).
  - Section 2.2 (L234--240): `igusaZetaSet_preimageResidue_eq_ratPoly_div`
    (Lemma `first-important`).
  - Section 2.2 (L245--295): `igusaZetaSet_eq_of_add_pow_mul` (Proposition `ezlemma`).
  - Section 2.2 (L298--306): `igusaZetaSet_eq_of_add_pow_mul_of_no_critical`
    (Corollary `second-important`).
-/

public section

open Filter MeasureTheory Set ValuativeRel
open scoped Polynomial

namespace Papers.arxiv_2412_08354

section ConsecutivePhase

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-! ### Part 1: Finiteness of `iterSingularSet` and Consecutive Expansion -/

/-- For any finite index type `ι` and residue-field lift `R`, every iterated singular set
`iterSingularSet π R f Dbar k` (`I_k(f, D)`) is finite. -/
theorem iterSingularSet_finite {ι : Type*} [Finite ι]
    {R : Set 𝒪[K]} (hR : IsResidueLift K R) (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K])
    (Dbar : Set (ι → 𝓀[K])) (k : ℕ) :
    (iterSingularSet π R f Dbar k).Finite := by
  induction k with
  | zero =>
    rw [iterSingularSet_zero]
    exact Set.finite_singleton []
  | succ m ih =>
    cases m with
    | zero =>
      rw [iterSingularSet_one]
      exact (singularLiftSet_finite hR f Dbar).image _
    | succ j =>
      rw [iterSingularSet_succ_succ, show {Qs | ∃ Ps ∈ iterSingularSet π R f Dbar (j + 1),
          ∃ P ∈ singularLiftSet R (iterPoly π f Ps) Set.univ, Qs = Ps ++ [P]} =
          ⋃ Ps ∈ iterSingularSet π R f Dbar (j + 1),
            (fun P ↦ Ps ++ [P]) '' singularLiftSet R (iterPoly π f Ps) Set.univ from
        Set.ext fun Qs ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop]
          exact ⟨fun ⟨Ps, hPs, P, hP, h⟩ ↦ ⟨Ps, hPs, P, hP, h.symm⟩,
            fun ⟨Ps, hPs, P, hP, h⟩ ↦ ⟨Ps, hPs, P, hP, h.symm⟩⟩]
      exact ih.biUnion fun Ps _ ↦ (singularLiftSet_finite hR (iterPoly π f Ps) Set.univ).image _

private lemma nuCount_eq_of_reducePoly_eq {ι : Type*} [Fintype ι]
    {f g : MvPolynomial ι 𝒪[K]} (h : reducePoly f = reducePoly g) (Dbar : Set (ι → 𝓀[K])) :
    nuCount K f Dbar = nuCount K g Dbar := by
  simp only [nuCount_def, h]

private lemma sigmaCount_eq_of_reducePoly_eq {ι : Type*} [Fintype ι]
    {f g : MvPolynomial ι 𝒪[K]} (h : reducePoly f = reducePoly g) (Dbar : Set (ι → 𝓀[K])) :
    sigmaCount K f Dbar = sigmaCount K g Dbar := by
  simp only [sigmaCount_def, h]

private lemma igusaZetaSet_iter_expansion_step [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    {R : Set 𝒪[K]} (hR : IsResidueLift K R) (Dbar : Set (ι → 𝓀[K]))
    (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    (Nat.card 𝓀[K] : ℂ) ^ (-(((N + 1) * Fintype.card ι : ℕ) : ℂ)) *
        ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar (N + 1)).toFinset,
          (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) *
            igusaZeta K (iterPoly π f Ps) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(((N + 1) * Fintype.card ι : ℕ) : ℂ)) *
          ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar (N + 1)).toFinset,
            (nuCount K (iterPoly π f Ps) Set.univ : ℂ) *
              (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) +
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) *
          ((Nat.card 𝓀[K] : ℂ) ^ (-(((N + 1) * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar (N + 1)).toFinset,
              (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
                (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s))) +
        (Nat.card 𝓀[K] : ℂ) ^ (-(((N + 2) * Fintype.card ι : ℕ) : ℂ)) *
          ∑ Qs ∈ (iterSingularSet_finite hR π f Dbar (N + 2)).toFinset,
            (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Qs : ℂ) * s)) *
              igusaZeta K (iterPoly π f Qs) s := by
  classical
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  set q : ℂ := (Nat.card 𝓀[K] : ℂ)
  set smooth : ℂ := (1 - q⁻¹) * q ^ (-s) / (1 - q ^ (-1 - s))
  set S := (iterSingularSet_finite hR π f Dbar (N + 1)).toFinset
  have hexp : ∀ Ps ∈ S,
      q ^ (-((iterExpSum π f Ps : ℂ) * s)) * igusaZeta K (iterPoly π f Ps) s =
        (nuCount K (iterPoly π f Ps) Set.univ : ℂ) * q ^ (-((iterExpSum π f Ps : ℂ) * s)) +
          smooth * ((sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
            q ^ (-((iterExpSum π f Ps : ℂ) * s))) +
          q ^ (-(Fintype.card ι : ℂ)) *
            ∑ P ∈ (singularLiftSet_finite hR (iterPoly π f Ps) Set.univ).toFinset,
              q ^ (-((iterExpSum π f (Ps ++ [P]) : ℂ) * s)) *
                igusaZeta K (iterPoly π f (Ps ++ [P])) s := fun Ps _ ↦ by
    rw [igusaZeta_def, ← preimageResidue_univ_eq_integerBox,
      igusa_stationary_phase hπ hR Set.univ (iterPoly π f Ps) hs]
    rw [mul_add, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (mul_comm _ _) ?_) ?_
    · change q ^ (-((iterExpSum π f Ps : ℂ) * s)) *
          ((sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) * smooth) = _
      ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [iterPoly_append_singleton, iterExpSum_append_singleton, ← mul_assoc, ← mul_assoc,
        ← Complex.cpow_add _ _ hq0, ← Complex.cpow_add _ _ hq0]
      congr 2
      push_cast
      ring
  have hsum :
      ∑ Ps ∈ S, q ^ (-((iterExpSum π f Ps : ℂ) * s)) * igusaZeta K (iterPoly π f Ps) s =
        (∑ Ps ∈ S, (nuCount K (iterPoly π f Ps) Set.univ : ℂ) *
            q ^ (-((iterExpSum π f Ps : ℂ) * s))) +
          smooth * (∑ Ps ∈ S, (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
            q ^ (-((iterExpSum π f Ps : ℂ) * s))) +
          q ^ (-(Fintype.card ι : ℂ)) *
            ∑ Qs ∈ (iterSingularSet_finite hR π f Dbar (N + 2)).toFinset,
              q ^ (-((iterExpSum π f Qs : ℂ) * s)) * igusaZeta K (iterPoly π f Qs) s := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl ?_
    congr 1
    let T : (List (ι → 𝒪[K])) → Finset (ι → 𝒪[K]) :=
      fun Ps ↦ (singularLiftSet_finite hR (iterPoly π f Ps) Set.univ).toFinset
    have hsig :
        ∑ Ps ∈ S, ∑ P ∈ T Ps,
            q ^ (-((iterExpSum π f (Ps ++ [P]) : ℂ) * s)) *
              igusaZeta K (iterPoly π f (Ps ++ [P])) s =
          ∑ x ∈ S.sigma T,
            q ^ (-((iterExpSum π f (x.1 ++ [x.2]) : ℂ) * s)) *
              igusaZeta K (iterPoly π f (x.1 ++ [x.2])) s :=
      Finset.sum_sigma' S T fun Ps P ↦
        q ^ (-((iterExpSum π f (Ps ++ [P]) : ℂ) * s)) *
          igusaZeta K (iterPoly π f (Ps ++ [P])) s
    change ∑ Ps ∈ S, ∑ P ∈ T Ps,
        q ^ (-((iterExpSum π f (Ps ++ [P]) : ℂ) * s)) *
          igusaZeta K (iterPoly π f (Ps ++ [P])) s = _
    rw [hsig]
    refine Finset.sum_bij (fun x _ ↦ x.1 ++ [x.2]) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hx
      rw [Set.Finite.mem_toFinset, iterSingularSet_succ_succ]
      exact ⟨x.1, hx.1, x.2, hx.2, rfl⟩
    · intro x _ y _ hxy
      have hlen : x.1.length = y.1.length := by
        have h1 := congrArg List.length hxy
        simp only [List.length_append, List.length_singleton] at h1
        omega
      obtain ⟨h1, h2⟩ := List.append_inj hxy hlen
      have h2' : x.2 = y.2 := by simpa using h2
      cases x; cases y; simp only at h1 h2'; subst h1 h2'; rfl
    · intro Qs hQs
      rw [Set.Finite.mem_toFinset, iterSingularSet_succ_succ] at hQs
      rcases hQs with ⟨Ps, hPs, P, hP, rfl⟩
      exact ⟨⟨Ps, P⟩, Finset.mem_sigma.mpr ⟨(Set.Finite.mem_toFinset _).mpr hPs,
        (Set.Finite.mem_toFinset _).mpr hP⟩, rfl⟩
  rw [hsum, mul_add, mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (by ring)) ?_
  rw [← mul_assoc, ← Complex.cpow_add _ _ hq0]
  congr 2
  push_cast
  ring

/-- Depth-`N` consecutive stationary phase expansion of
`igusaZetaSet K (preimageResidue K Dbar) f s` for `0 < s.re`, matching `\ref{expansion}` with the
depth-`(N + 1)` remainder sum. -/
theorem igusaZetaSet_iter_expansion [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    {R : Set 𝒪[K]} (hR : IsResidueLift K R) (Dbar : Set (ι → 𝓀[K]))
    (f : MvPolynomial ι 𝒪[K]) (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaSet K (preimageResidue K Dbar) f s =
      (nuCount K f Dbar : ℂ) +
        (sigmaCount K f Dbar : ℂ) *
          ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) +
        ∑ k ∈ Finset.Icc 1 N,
          (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
              (nuCount K (iterPoly π f Ps) Set.univ : ℂ) *
                (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) +
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) *
          ∑ k ∈ Finset.Icc 1 N,
            (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
              ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
                (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
                  (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) +
        (Nat.card 𝓀[K] : ℂ) ^ (-(((N + 1) * Fintype.card ι : ℕ) : ℂ)) *
          ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar (N + 1)).toFinset,
            (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) *
              igusaZeta K (iterPoly π f Ps) s := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  induction N with
  | zero =>
    rw [igusa_stationary_phase hπ hR Dbar f hs]
    have hIcc0 : Finset.Icc 1 0 = ∅ := rfl
    simp only [hIcc0, Finset.sum_empty, mul_zero, add_zero]
    have hsum1 :
        ∑ P ∈ (singularLiftSet_finite hR f Dbar).toFinset,
            (Nat.card 𝓀[K] : ℂ) ^ (-(Fintype.card ι : ℂ) - (stepExp π f P : ℂ) * s) *
              igusaZeta K (stepPoly π f P) s =
          (Nat.card 𝓀[K] : ℂ) ^ (-(((0 + 1) * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar (0 + 1)).toFinset,
              (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) *
                igusaZeta K (iterPoly π f Ps) s := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun P _ ↦ [P]) ?_ ?_ ?_ ?_
      · intro P hP
        rw [Set.Finite.mem_toFinset, iterSingularSet_one]
        exact ⟨P, (Set.Finite.mem_toFinset _).mp hP, rfl⟩
      · intro P₁ _ P₂ _ h; simpa using h
      · intro Ps hPs
        rw [Set.Finite.mem_toFinset, iterSingularSet_one] at hPs
        rcases hPs with ⟨P, hP, rfl⟩
        exact ⟨P, (Set.Finite.mem_toFinset _).mpr hP, rfl⟩
      · intro P _
        rw [iterExpSum_cons, iterExpSum_nil, add_zero, iterPoly_cons, iterPoly_nil, ← mul_assoc,
          ← Complex.cpow_add _ _ hq0]
        congr 2
        push_cast
        ring
    rw [hsum1]
  | succ N ih =>
    rw [ih, add_assoc _ _ ((Nat.card 𝓀[K] : ℂ) ^ _ * _),
      igusaZetaSet_iter_expansion_step hπ hR Dbar f hs N]
    set q : ℂ := (Nat.card 𝓀[K] : ℂ)
    set smooth : ℂ := (1 - q⁻¹) * q ^ (-s) / (1 - q ^ (-1 - s))
    set A : ℂ := (nuCount K f Dbar : ℂ) + (sigmaCount K f Dbar : ℂ) * smooth
    set S₁ : ℂ := ∑ k ∈ Finset.Icc 1 N, q ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
      ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
        (nuCount K (iterPoly π f Ps) Set.univ : ℂ) * q ^ (-((iterExpSum π f Ps : ℂ) * s))
    set S₂ : ℂ := ∑ k ∈ Finset.Icc 1 N, q ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
      ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
        (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) * q ^ (-((iterExpSum π f Ps : ℂ) * s))
    set T₁ : ℂ := q ^ (-(((N + 1) * Fintype.card ι : ℕ) : ℂ)) *
      ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar (N + 1)).toFinset,
        (nuCount K (iterPoly π f Ps) Set.univ : ℂ) * q ^ (-((iterExpSum π f Ps : ℂ) * s))
    set T₂ : ℂ := q ^ (-(((N + 1) * Fintype.card ι : ℕ) : ℂ)) *
      ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar (N + 1)).toFinset,
        (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) * q ^ (-((iterExpSum π f Ps : ℂ) * s))
    set R' : ℂ := q ^ (-(((N + 2) * Fintype.card ι : ℕ) : ℂ)) *
      ∑ Qs ∈ (iterSingularSet_finite hR π f Dbar (N + 2)).toFinset,
        q ^ (-((iterExpSum π f Qs : ℂ) * s)) * igusaZeta K (iterPoly π f Qs) s
    have hIcc1 :
        ∑ k ∈ Finset.Icc 1 (N + 1), q ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
          ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
            (nuCount K (iterPoly π f Ps) Set.univ : ℂ) *
              q ^ (-((iterExpSum π f Ps : ℂ) * s)) = S₁ + T₁ :=
      Finset.sum_Icc_succ_top (Nat.succ_pos N) _
    have hIcc2 :
        ∑ k ∈ Finset.Icc 1 (N + 1), q ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
          ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
            (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
              q ^ (-((iterExpSum π f Ps : ℂ) * s)) = S₂ + T₂ :=
      Finset.sum_Icc_succ_top (Nat.succ_pos N) _
    rw [hIcc1, hIcc2]
    change A + S₁ + (smooth * S₂ + (T₁ + smooth * T₂ + R')) =
      A + (S₁ + T₁) + smooth * (S₂ + T₂) + R'
    ring

/-- **Consecutive Stationary Phase Formula** (`arXiv:2412.08354`, Section 2.2, `\ref{expansion}`):
when `f` has no singular points in `preimageResidueInt K Dbar`, expanding to depth
`m = maxIterDepth π R f Dbar` eliminates the remainder integral completely. -/
theorem igusaZetaSet_consecutive_stationary_phase
    [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    {π : 𝒪[K]} (hπ : Irreducible π) {R : Set 𝒪[K]} (hR : IsResidueLift K R)
    (Dbar : Set (ι → 𝓀[K])) (f : MvPolynomial ι 𝒪[K])
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {s : ℂ} (hs : 0 < s.re) :
    igusaZetaSet K (preimageResidue K Dbar) f s =
      (nuCount K f Dbar : ℂ) +
        (sigmaCount K f Dbar : ℂ) *
          ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) +
        ∑ k ∈ Finset.Icc 1 (maxIterDepth π R f Dbar),
          (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
              (nuCount K (iterPoly π f Ps) Set.univ : ℂ) *
                (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) +
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) *
          ∑ k ∈ Finset.Icc 1 (maxIterDepth π R f Dbar),
            (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
              ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
                (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
                  (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) := by
  have hempty :
      (iterSingularSet_finite hR π f Dbar (maxIterDepth π R f Dbar + 1)).toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty]
    exact iterSingularSet_eq_empty_of_gt_maxIterDepth hπ hns (Nat.lt_succ_self _)
  rw [igusaZetaSet_iter_expansion hπ hR Dbar f (maxIterDepth π R f Dbar) hs, hempty,
    Finset.sum_empty, mul_zero, add_zero]

/-! ### Part 2: Rationality on Residue Preimages (Lemma `first-important`) -/

private lemma inv_pow_eq_cpow_neg_natCast (m : ℕ) :
    ((Nat.card 𝓀[K] : ℂ)⁻¹) ^ m = (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ)) := by
  rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]

private lemma q_cpow_neg_natCast_mul (E : ℕ) (s : ℂ) :
    ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ E = (Nat.card 𝓀[K] : ℂ) ^ (-((E : ℂ) * s)) := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- **Lemma `first-important`** (`arXiv:2412.08354`, Section 2.2):
if `f` has no singular points in `preimageResidueInt K Dbar`, then there exists a univariate
rational polynomial `P : ℚ[X]` (independent of `s`) such that for all `0 < s.re`,
`igusaZetaSet K (preimageResidue K Dbar) f s = P(q^{-s}) / (1 - q^{-1-s})`. -/
theorem igusaZetaSet_preimageResidue_eq_ratPoly_div
    [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (Dbar : Set (ι → 𝓀[K])) (f : MvPolynomial ι 𝒪[K])
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaSet K (preimageResidue K Dbar) f s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨R, hR⟩ := exists_isResidueLift K
  let qQ : ℚ := (Nat.card 𝓀[K] : ℚ)
  let n : ℕ := Fintype.card ι
  let m : ℕ := maxIterDepth π R f Dbar
  let lin : ℚ[X] := 1 - Polynomial.C qQ⁻¹ * Polynomial.X
  let P : ℚ[X] :=
    Polynomial.C (nuCount K f Dbar) * lin +
      Polynomial.C (sigmaCount K f Dbar * (1 - qQ⁻¹)) * Polynomial.X +
      (∑ k ∈ Finset.Icc 1 m,
        Polynomial.C (qQ⁻¹ ^ (k * n)) *
          ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
            Polynomial.C (nuCount K (iterPoly π f Ps) Set.univ) *
              Polynomial.X ^ iterExpSum π f Ps) * lin +
      Polynomial.C (1 - qQ⁻¹) * Polynomial.X *
        ∑ k ∈ Finset.Icc 1 m,
          Polynomial.C (qQ⁻¹ ^ (k * n)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
              Polynomial.C (sigmaCount K (iterPoly π f Ps) Set.univ) *
                Polynomial.X ^ iterExpSum π f Ps
  refine ⟨P, fun s hs ↦ ?_⟩
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hden : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s) ≠ 0 := one_sub_q_pow_neg_one_sub_ne_zero hs
  let T : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-s)
  let qC : ℂ := (Nat.card 𝓀[K] : ℂ)
  have hlin : Polynomial.aeval T lin = 1 - qC ^ (-1 - s) := by
    simp only [lin, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast, Rat.cast_inv, Rat.cast_natCast, qQ, qC]
    rw [show qC⁻¹ * T = qC ^ (-1 - s) by
      change qC⁻¹ * qC ^ (-s) = qC ^ (-1 - s)
      rw [← Complex.cpow_neg_one qC, ← Complex.cpow_add _ _ hq0, ← sub_eq_add_neg]]
  have haevalP :
      Polynomial.aeval T P =
        (nuCount K f Dbar : ℂ) * (1 - qC ^ (-1 - s)) +
          (sigmaCount K f Dbar : ℂ) * ((1 - qC⁻¹) * T) +
          (∑ k ∈ Finset.Icc 1 m,
            qC ^ (-((k * n : ℕ) : ℂ)) *
              ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
                (nuCount K (iterPoly π f Ps) Set.univ : ℂ) *
                  qC ^ (-((iterExpSum π f Ps : ℂ) * s))) * (1 - qC ^ (-1 - s)) +
          ((1 - qC⁻¹) * T) *
            ∑ k ∈ Finset.Icc 1 m,
              qC ^ (-((k * n : ℕ) : ℂ)) *
                ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
                  (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
                    qC ^ (-((iterExpSum π f Ps : ℂ) * s)) := by
    simp only [P, map_add, map_mul, map_sum, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      hlin, eq_ratCast, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast,
      qQ, qC, T, inv_pow_eq_cpow_neg_natCast, q_cpow_neg_natCast_mul, mul_assoc]
  set D : ℂ := 1 - qC ^ (-1 - s)
  set N₀ : ℂ := (1 - qC⁻¹) * T
  set A : ℂ := (nuCount K f Dbar : ℂ)
  set B : ℂ := (sigmaCount K f Dbar : ℂ)
  set S₁ : ℂ := ∑ k ∈ Finset.Icc 1 m, qC ^ (-((k * n : ℕ) : ℂ)) *
    ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
      (nuCount K (iterPoly π f Ps) Set.univ : ℂ) * qC ^ (-((iterExpSum π f Ps : ℂ) * s))
  set S₂ : ℂ := ∑ k ∈ Finset.Icc 1 m, qC ^ (-((k * n : ℕ) : ℂ)) *
    ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
      (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) * qC ^ (-((iterExpSum π f Ps : ℂ) * s))
  have h1 : B * (N₀ / D) * D = B * N₀ := by rw [mul_assoc, div_mul_cancel₀ _ hden]
  have h2 : N₀ / D * S₂ * D = N₀ * S₂ := by rw [mul_right_comm, div_mul_cancel₀ _ hden]
  rw [igusaZetaSet_consecutive_stationary_phase hπ hR Dbar f hns hs, haevalP, eq_div_iff hden]
  change (A + B * (N₀ / D) + S₁ + (N₀ / D) * S₂) * D = A * D + B * N₀ + S₁ * D + N₀ * S₂
  calc (A + B * (N₀ / D) + S₁ + (N₀ / D) * S₂) * D
      = A * D + B * (N₀ / D) * D + S₁ * D + (N₀ / D) * S₂ * D := by ring
    _ = A * D + B * N₀ + S₁ * D + N₀ * S₂ := by rw [h1, h2]

/-! ### Part 3: Perturbation Invariance (`ezlemma` and `second-important`) -/

/-- **Proposition `ezlemma`** (`arXiv:2412.08354`, Section 2.2):
if `f` has no singular points in `preimageResidueInt K Dbar` and `C(f, D) + m(f, D) < β`, then
`igusaZetaSet K (preimageResidue K Dbar) f s =
  igusaZetaSet K (preimageResidue K Dbar) (f + C (π ^ β) * g) s`. -/
theorem igusaZetaSet_eq_of_add_pow_mul
    [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    {π : 𝒪[K]} (hπ : Irreducible π) {R : Set 𝒪[K]} (hR : IsResidueLift K R)
    (Dbar : Set (ι → 𝓀[K])) (f g : MvPolynomial ι 𝒪[K])
    (hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P)
    {β : ℕ}
    (hβ : supSingIndex f (preimageResidueInt K Dbar) +
      (maxIterDepth π R f Dbar : ℕ∞) < (β : ℕ∞))
    {s : ℂ} (hs : 0 < s.re) :
    igusaZetaSet K (preimageResidue K Dbar) f s =
      igusaZetaSet K (preimageResidue K Dbar) (f + MvPolynomial.C (π ^ β) * g) s := by
  set F : MvPolynomial ι 𝒪[K] := f + MvPolynomial.C (π ^ β) * g
  set m : ℕ := maxIterDepth π R f Dbar
  obtain ⟨hred, hsets, hdata, hemptyF⟩ := perturbation_iter_eq hπ hns (R := R) rfl hβ
  have hemptyf : iterSingularSet π R f Dbar (m + 1) = ∅ :=
    iterSingularSet_eq_empty_of_gt_maxIterDepth hπ hns (Nat.lt_succ_self m)
  rw [igusaZetaSet_iter_expansion hπ hR Dbar f m hs,
    igusaZetaSet_iter_expansion hπ hR Dbar F m hs]
  have hfin_f : (iterSingularSet_finite hR π f Dbar (m + 1)).toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty]; exact hemptyf
  have hfin_F : (iterSingularSet_finite hR π F Dbar (m + 1)).toFinset = ∅ := by
    rw [Set.Finite.toFinset_eq_empty]; exact hemptyF
  simp only [hfin_f, hfin_F, Finset.sum_empty, mul_zero, add_zero]
  have hnu : nuCount K f Dbar = nuCount K F Dbar := nuCount_eq_of_reducePoly_eq hred.symm Dbar
  have hsig : sigmaCount K f Dbar = sigmaCount K F Dbar :=
    sigmaCount_eq_of_reducePoly_eq hred.symm Dbar
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 m,
          (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
              (nuCount K (iterPoly π f Ps) Set.univ : ℂ) *
                (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) =
        ∑ k ∈ Finset.Icc 1 m,
          (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π F Dbar k).toFinset,
              (nuCount K (iterPoly π F Ps) Set.univ : ℂ) *
                (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π F Ps : ℂ) * s)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hfin_eq :
        (iterSingularSet_finite hR π f Dbar k).toFinset =
          (iterSingularSet_finite hR π F Dbar k).toFinset := by
      ext Ps
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      dsimp only [F]
      rw [hsets k hk.1 hk.2]
    congr 1
    refine Finset.sum_congr hfin_eq fun Ps hPs ↦ ?_
    rw [Set.Finite.mem_toFinset] at hPs
    dsimp only [F] at hPs
    rw [hsets k hk.1 hk.2] at hPs
    obtain ⟨hE, hRps⟩ := hdata k hk.1 hk.2 Ps hPs
    rw [hE, nuCount_eq_of_reducePoly_eq hRps.symm Set.univ]
  have hsum2 :
      ∑ k ∈ Finset.Icc 1 m,
          (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π f Dbar k).toFinset,
              (sigmaCount K (iterPoly π f Ps) Set.univ : ℂ) *
                (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π f Ps : ℂ) * s)) =
        ∑ k ∈ Finset.Icc 1 m,
          (Nat.card 𝓀[K] : ℂ) ^ (-((k * Fintype.card ι : ℕ) : ℂ)) *
            ∑ Ps ∈ (iterSingularSet_finite hR π F Dbar k).toFinset,
              (sigmaCount K (iterPoly π F Ps) Set.univ : ℂ) *
                (Nat.card 𝓀[K] : ℂ) ^ (-((iterExpSum π F Ps : ℂ) * s)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hfin_eq :
        (iterSingularSet_finite hR π f Dbar k).toFinset =
          (iterSingularSet_finite hR π F Dbar k).toFinset := by
      ext Ps
      rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      dsimp only [F]
      rw [hsets k hk.1 hk.2]
    congr 1
    refine Finset.sum_congr hfin_eq fun Ps hPs ↦ ?_
    rw [Set.Finite.mem_toFinset] at hPs
    dsimp only [F] at hPs
    rw [hsets k hk.1 hk.2] at hPs
    obtain ⟨hE, hRps⟩ := hdata k hk.1 hk.2 Ps hPs
    rw [hE, sigmaCount_eq_of_reducePoly_eq hRps.symm Set.univ]
  rw [hnu, hsig, hsum1, hsum2]

/-- **Corollary `second-important`** (`arXiv:2412.08354`, Section 2.2):
if `f` has no critical points in `preimageResidueInt K Dbar` and `2 * c(f, D) + 1 < β`, then
`igusaZetaSet K (preimageResidue K Dbar) f s =
  igusaZetaSet K (preimageResidue K Dbar) (f + C (π ^ β) * g) s`. -/
theorem igusaZetaSet_eq_of_add_pow_mul_of_no_critical
    [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    {π : 𝒪[K]} (hπ : Irreducible π)
    (Dbar : Set (ι → 𝓀[K])) (f g : MvPolynomial ι 𝒪[K])
    (hnc : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsCriticalPoint f P)
    {β : ℕ}
    (hβ : 2 * supCritIndex f (preimageResidueInt K Dbar) + 1 < (β : ℕ∞))
    {s : ℂ} (hs : 0 < s.re) :
    igusaZetaSet K (preimageResidue K Dbar) f s =
      igusaZetaSet K (preimageResidue K Dbar) (f + MvPolynomial.C (π ^ β) * g) s := by
  obtain ⟨R, hR⟩ := exists_isResidueLift K
  have hns : ∀ P ∈ preimageResidueInt K Dbar, ¬ IsSingularPoint f P := fun P hP hs' ↦
    hnc P hP ((isSingularPoint_def _ _).mp hs').2
  have hle :
      supSingIndex f (preimageResidueInt K Dbar) + (maxIterDepth π R f Dbar : ℕ∞) ≤
        2 * supCritIndex f (preimageResidueInt K Dbar) + 1 := by
    calc
      supSingIndex f (preimageResidueInt K Dbar) + (maxIterDepth π R f Dbar : ℕ∞)
          ≤ supSingIndex f (preimageResidueInt K Dbar) +
              (supSingIndex f (preimageResidueInt K Dbar) + 1) :=
            add_le_add le_rfl (maxIterDepth_le_supSingIndex_add_one hπ hns)
      _ ≤ supCritIndex f (preimageResidueInt K Dbar) +
            (supCritIndex f (preimageResidueInt K Dbar) + 1) :=
            add_le_add (supSingIndex_le_supCritIndex f _)
              (add_le_add (supSingIndex_le_supCritIndex f _) le_rfl)
      _ = 2 * supCritIndex f (preimageResidueInt K Dbar) + 1 := by
            rw [← add_assoc, ← two_mul]
  exact igusaZetaSet_eq_of_add_pow_mul hπ hR Dbar f g hns (hle.trans_lt hβ) hs

/-! ### Part 4: Unit-Locus Specializations for Sections 4.1 and 4.2 -/

private lemma igusaZetaRegion_singleton_zero_eq [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZetaRegion K {(0 : ι → ℝ)} f s =
      igusaZetaSet K (preimageResidue K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0}) f s := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have h0 : ({fun i : ι ↦ (((0 : ι → ℕ) i : ℕ) : ℝ)} : Set (ι → ℝ)) = {(0 : ι → ℝ)} := by
    congr 1; ext; simp
  have hwt : vecWeight (0 : ι → ℕ) = 0 := by simp [vecWeight_def]
  have hsc : monomialScale π (0 : ι → ℕ) f = f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have h := igusaZetaRegion_singleton_nat hπ (0 : ι → ℕ) f s
  rw [h0, hwt, hsc] at h
  simpa using h

private lemma prodRegion_singleton_zero (ι κ : Type*) :
    prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)} = {(0 : ι ⊕ κ → ℝ)} := by
  ext z
  simp only [mem_prodRegion_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hl, hr⟩ ↦ funext fun u ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · cases u with
    | inl i => exact congr_fun hl i
    | inr j => exact congr_fun hr j
  · exact funext fun i ↦ congr_fun h (Sum.inl i)
  · exact funext fun j ↦ congr_fun h (Sum.inr j)

/-- Specialization of Lemma `first-important` to the unit valuation shell `{(0 : ι → ℝ)}`. -/
theorem igusaZetaRegion_singleton_zero_ratPoly_div
    [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K])
    (hnc : ∀ P ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0},
      ¬ IsCriticalPoint f P) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K {(0 : ι → ℝ)} f s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  simp_rw [igusaZetaRegion_singleton_zero_eq]
  exact igusaZetaSet_preimageResidue_eq_ratPoly_div _ f fun P hP hs ↦
    hnc P hP ((isSingularPoint_def _ _).mp hs).2

/-- Specialization of Lemma `first-important` to `thomSebastiani f g` on the unit valuation shell
`prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}` when either `f` or `g` has no critical points on
units. -/
theorem igusaZetaRegion_singleton_zero_thomSebastiani_ratPoly_div
    [MeasurableSpace K] [BorelSpace K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (hfg :
      (∀ P ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0},
        ¬ IsCriticalPoint f P) ∨
      (∀ Q ∈ preimageResidueInt K {Qbar : κ → 𝓀[K] | ∀ j, Qbar j ≠ 0},
        ¬ IsCriticalPoint g Q)) :
    ∃ P : ℚ[X], ∀ s : ℂ, 0 < s.re →
      igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}) (thomSebastiani f g) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  rw [prodRegion_singleton_zero]
  refine igusaZetaRegion_singleton_zero_ratPoly_div (thomSebastiani f g) fun P hP hcrit ↦ ?_
  rw [mem_preimageResidueInt_iff] at hP
  have hsplit : P = Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) := funext fun u ↦ by cases u <;> rfl
  rw [hsplit, isCriticalPoint_thomSebastiani_iff] at hcrit
  rcases hfg with hf | hg
  · exact hf (P ∘ Sum.inl) (mem_preimageResidueInt_iff.mpr fun i ↦ hP (Sum.inl i)) hcrit.1
  · exact hg (P ∘ Sum.inr) (mem_preimageResidueInt_iff.mpr fun j ↦ hP (Sum.inr j)) hcrit.2

/-- Specialization of Corollary `second-important` to the unit valuation shell `{(0 : ι → ℝ)}`
and `Dbar = {Pbar | ∀ i, Pbar i ≠ 0}`. -/
theorem igusaZetaRegion_singleton_zero_perturbation
    [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    {π : 𝒪[K]} (hπ : Irreducible π) (f g : MvPolynomial ι 𝒪[K])
    (hnc : ∀ P ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0},
      ¬ IsCriticalPoint f P)
    {β : ℕ}
    (hβ : 2 * supCritIndex f (preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0}) + 1 <
      (β : ℕ∞))
    {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K {(0 : ι → ℝ)} f s =
      igusaZetaRegion K {(0 : ι → ℝ)} (f + MvPolynomial.C (π ^ β) * g) s := by
  rw [igusaZetaRegion_singleton_zero_eq, igusaZetaRegion_singleton_zero_eq]
  exact igusaZetaSet_eq_of_add_pow_mul_of_no_critical hπ _ f g hnc hβ hs

/-- Left Thom--Sebastiani perturbation invariance on `prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}`. -/
theorem igusaZetaRegion_prodRegion_zero_perturbation_left
    [MeasurableSpace K] [BorelSpace K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π) (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (hnc : ∀ P ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0},
      ¬ IsCriticalPoint f P)
    {β : ℕ}
    (hβ : 2 * supCritIndex f (preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0}) + 1 <
      (β : ℕ∞))
    {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}) (thomSebastiani f 0) s =
      igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)})
        (thomSebastiani f (MvPolynomial.C (π ^ β) * g)) s := by
  rw [prodRegion_singleton_zero,
    show thomSebastiani f (MvPolynomial.C (π ^ β) * g) =
        thomSebastiani f (0 : MvPolynomial κ 𝒪[K]) +
          MvPolynomial.C (π ^ β) * MvPolynomial.rename Sum.inr g by
      rw [thomSebastiani_def, thomSebastiani_def, map_zero, add_zero, map_mul,
        MvPolynomial.rename_C]]
  refine igusaZetaRegion_singleton_zero_perturbation hπ (thomSebastiani f 0) _
    (fun P hP hcrit ↦ ?_) ?_ hs
  · rw [mem_preimageResidueInt_iff] at hP
    rw [show P = Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) from funext fun u ↦ by cases u <;> rfl,
      isCriticalPoint_thomSebastiani_iff] at hcrit
    exact hnc _ (mem_preimageResidueInt_iff.mpr fun i ↦ hP (Sum.inl i)) hcrit.1
  · have hsup :
        supCritIndex (thomSebastiani f (0 : MvPolynomial κ 𝒪[K]))
            (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) ≤
          supCritIndex f (preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0}) := by
      have hset :
          preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0} =
            {z : ι ⊕ κ → 𝒪[K] |
              (z ∘ Sum.inl) ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0} ∧
              (z ∘ Sum.inr) ∈ preimageResidueInt K {Qbar : κ → 𝓀[K] | ∀ j, Qbar j ≠ 0}} := by
        ext z
        simp only [mem_preimageResidueInt_iff, Set.mem_ofPred_eq, Function.comp_apply, Sum.forall]
      rw [hset]
      exact supCritIndex_thomSebastiani_le_left f 0 _ _
    exact (add_le_add (mul_le_mul_right hsup 2) le_rfl).trans_lt hβ

/-- Right Thom--Sebastiani perturbation invariance on `prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}`. -/
theorem igusaZetaRegion_prodRegion_zero_perturbation_right
    [MeasurableSpace K] [BorelSpace K] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : 𝒪[K]} (hπ : Irreducible π) (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (hnc : ∀ Q ∈ preimageResidueInt K {Qbar : κ → 𝓀[K] | ∀ j, Qbar j ≠ 0},
      ¬ IsCriticalPoint g Q)
    {β : ℕ}
    (hβ : 2 * supCritIndex g (preimageResidueInt K {Qbar : κ → 𝓀[K] | ∀ j, Qbar j ≠ 0}) + 1 <
      (β : ℕ∞))
    {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)}) (thomSebastiani 0 g) s =
      igusaZetaRegion K (prodRegion {(0 : ι → ℝ)} {(0 : κ → ℝ)})
        (thomSebastiani (MvPolynomial.C (π ^ β) * f) g) s := by
  rw [prodRegion_singleton_zero,
    show thomSebastiani (MvPolynomial.C (π ^ β) * f) g =
        thomSebastiani (0 : MvPolynomial ι 𝒪[K]) g +
          MvPolynomial.C (π ^ β) * MvPolynomial.rename Sum.inl f by
      rw [thomSebastiani_def, thomSebastiani_def, map_zero, zero_add, map_mul,
        MvPolynomial.rename_C]
      ring]
  refine igusaZetaRegion_singleton_zero_perturbation hπ (thomSebastiani 0 g) _
    (fun P hP hcrit ↦ ?_) ?_ hs
  · rw [mem_preimageResidueInt_iff] at hP
    rw [show P = Sum.elim (P ∘ Sum.inl) (P ∘ Sum.inr) from funext fun u ↦ by cases u <;> rfl,
      isCriticalPoint_thomSebastiani_iff] at hcrit
    exact hnc _ (mem_preimageResidueInt_iff.mpr fun j ↦ hP (Sum.inr j)) hcrit.2
  · have hsup :
        supCritIndex (thomSebastiani (0 : MvPolynomial ι 𝒪[K]) g)
            (preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0}) ≤
          supCritIndex g (preimageResidueInt K {Qbar : κ → 𝓀[K] | ∀ j, Qbar j ≠ 0}) := by
      have hset :
          preimageResidueInt K {Pbar : ι ⊕ κ → 𝓀[K] | ∀ u, Pbar u ≠ 0} =
            {z : ι ⊕ κ → 𝒪[K] |
              (z ∘ Sum.inl) ∈ preimageResidueInt K {Pbar : ι → 𝓀[K] | ∀ i, Pbar i ≠ 0} ∧
              (z ∘ Sum.inr) ∈ preimageResidueInt K {Qbar : κ → 𝓀[K] | ∀ j, Qbar j ≠ 0}} := by
        ext z
        simp only [mem_preimageResidueInt_iff, Set.mem_ofPred_eq, Function.comp_apply, Sum.forall]
      rw [hset]
      exact supCritIndex_thomSebastiani_le_right 0 g _ _
    exact (add_le_add (mul_le_mul_right hsup 2) le_rfl).trans_lt hβ

end ConsecutivePhase

end Papers.arxiv_2412_08354
