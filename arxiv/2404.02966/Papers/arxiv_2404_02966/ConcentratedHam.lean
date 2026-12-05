module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.Concentrated
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Concentrated `k`-Local Strings and Hamiltonians

This module formalizes concentrated `k`-local strings and concentrated `k`-local Hamiltonians
`H(c, κ, k, d)` from Appendix D of `arXiv:2404.02966`, including rescaling, locality padding,
convexity, compactness via Carathéodory's theorem (`TauCeti.Analysis.Convex.Caratheodory`),
interval-integral closure via `Convex.set_average_mem`, and Lemmas
`lem:geometrically-local-is-also-concentrated`, `lem:norm-of-concentrated-H`, and
`lem:commutator-between-H-K`.

## Main definitions

* `Papers.arxiv_2404_02966.IsConcentratedString`: products of `k` concentrated operators with
  center set `S` (Appendix D, main.tex:L806).
* `IsConcentratedHam`: concentrated `k`-local Hamiltonians `H(c, κ, k, d)`
  (Appendix D, `def:concentrated-k-local-H`).

## Main results

* `isCompact_isConcentratedHam`, `isConcentratedHam_intervalIntegral`: compactness and
  interval-integral closure of `H(c, κ, k, d)`.
* `isConcentratedHam_of_isGeometricallyLocal`: geometrically local Hamiltonians belong to
  `H(exp (χ / κ), κ, 1, 1)` (Appendix D, `lem:geometrically-local-is-also-concentrated`).
* `norm_le_of_isConcentratedHam`: `‖H‖ ≤ c^k * (κ + 1)^k * n * d`
  (Appendix D, `lem:norm-of-concentrated-H`).
* `isConcentratedHam_lie`: commutator closure `[H, K] ∈ H(c', 2κ, k₁ + k₂, d₁ d₂)` with verbatim
  `c' = c * (8 * (4κ + 1) * k₁ * k₂)^(1 / (k₁ + k₂))` (Appendix D, `lem:commutator-between-H-K`).
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section ConcentratedStringsAndHamiltonians

/-- A *concentrated `k`-local string* with center set `S` (Appendix D, main.tex:L806):
a product `A_1 * … * A_k` of `k` operators `A_j ∈ C_{i_j}(c, κ)` with `i_j ∈ Lattice n`
and `S = {i_1, …, i_k}`. -/
def IsConcentratedString (n k : ℕ) (c κ : ℝ) (S : Finset ℕ) (O : QubitOp n) : Prop :=
  ∃ (centers : Fin k → ℕ) (factors : Fin k → QubitOp n),
    (∀ j, centers j ∈ Lattice n) ∧
    S = Finset.univ.image centers ∧
    O = (List.ofFn factors).prod ∧
    ∀ j, IsConcentrated n (centers j) c κ (factors j)

/-- Unfolding characterization of `IsConcentratedString`. -/
lemma isConcentratedString_iff {n k : ℕ} {c κ : ℝ} {S : Finset ℕ} {O : QubitOp n} :
    IsConcentratedString n k c κ S O ↔
      ∃ (centers : Fin k → ℕ) (factors : Fin k → QubitOp n),
        (∀ j, centers j ∈ Lattice n) ∧
        S = Finset.univ.image centers ∧
        O = (List.ofFn factors).prod ∧
        ∀ j, IsConcentrated n (centers j) c κ (factors j) :=
  Iff.rfl

/-- Norm bound for a concentrated `k`-local string: `‖O‖ ≤ (c * (1 + κ)) ^ k`. -/
lemma IsConcentratedString.norm_le {n k : ℕ} {c κ : ℝ} {S : Finset ℕ} {O : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hO : IsConcentratedString n k c κ S O) :
    ‖O‖ ≤ (c * (1 + κ)) ^ k := by
  rcases hO with ⟨centers, factors, _, _, rfl, hfac⟩
  have hprod : ∀ {m : ℕ} (fs : Fin m → QubitOp n),
      (∀ j, ‖fs j‖ ≤ c * (1 + κ)) → ‖(List.ofFn fs).prod‖ ≤ (c * (1 + κ)) ^ m := by
    intro m
    induction m with
    | zero => intro fs _; simp
    | succ m ih =>
      intro fs hfs
      rw [List.ofFn_succ, List.prod_cons, pow_succ']
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hfs 0) (ih (fun j => fs j.succ) (fun j => hfs j.succ))
          (norm_nonneg _) (by positivity))
  exact hprod factors fun j => (hfac j).norm_le hc hκ

/-- Monotonicity of `IsConcentratedString` in `(c, κ)`. -/
lemma IsConcentratedString.mono {n k : ℕ} {c c' κ κ' : ℝ} {S : Finset ℕ} {O : QubitOp n}
    (hc : 0 ≤ c) (hcc' : c ≤ c') (hκ : 0 < κ) (hκκ' : κ ≤ κ')
    (hO : IsConcentratedString n k c κ S O) : IsConcentratedString n k c' κ' S O := by
  rcases hO with ⟨centers, factors, hlat, hS, hprod, hfac⟩
  exact ⟨centers, factors, hlat, hS, hprod, fun j => (hfac j).mono hc hcc' hκ hκκ'⟩

/-- Padding a concentrated `k₁`-local string to `k₂ ≥ k₁` when `1 ≤ k₁` and `1 ≤ c`,
by appending `1 ∈ C_{i_0}(c, κ)` factors while preserving the center set `S`. -/
lemma IsConcentratedString.pad {n k₁ k₂ : ℕ} {c κ : ℝ} {S : Finset ℕ} {O : QubitOp n}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hc : 1 ≤ c)
    (hO : IsConcentratedString n k₁ c κ S O) : IsConcentratedString n k₂ c κ S O := by
  rcases hO with ⟨centers, factors, hlat, hS, hprod, hfac⟩
  let i₀ : Fin k₁ := ⟨0, hk₁⟩
  let centers' : Fin k₂ → ℕ := fun j =>
    if hj : j.1 < k₁ then centers ⟨j.1, hj⟩ else centers i₀
  let factors' : Fin k₂ → QubitOp n := fun j =>
    if hj : j.1 < k₁ then factors ⟨j.1, hj⟩ else 1
  refine ⟨centers', factors', fun j => ?_, ?_, ?_, fun j => ?_⟩
  · dsimp only [centers']; split_ifs <;> exact hlat _
  · rw [hS]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, centers']
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, by simp [j.2]⟩
    · rintro ⟨j, rfl⟩
      split_ifs with hj
      · exact ⟨⟨j.1, hj⟩, rfl⟩
      · exact ⟨i₀, rfl⟩
  · rw [hprod]
    have hsplit : List.ofFn factors' =
        List.ofFn factors ++ List.replicate (k₂ - k₁) (1 : QubitOp n) := by
      refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
      rw [List.getElem_ofFn, List.getElem_append]
      by_cases hlt : idx < k₁
      · simp [factors', hlt]
      · simp [factors', hlt]
    rw [hsplit, List.prod_append, List.prod_replicate, one_pow, mul_one]
  · dsimp only [centers', factors']
    split_ifs with hj
    · exact hfac ⟨j.1, hj⟩
    · exact isConcentrated_one hc

/-- A *concentrated `k`-local Hamiltonian* with effective interaction degree `d`
(Appendix D, `def:concentrated-k-local-H`): `H = ∑_μ a_μ • H_μ` where each `H_μ` is a
concentrated `k`-local string with center set `S_μ` and `∑_{μ : l ∈ S_μ} |a_μ| ≤ d` for
every site `l ∈ Lattice n`. -/
def IsConcentratedHam (n : ℕ) (c κ : ℝ) (k : ℕ) (d : ℝ) (H : QubitOp n) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℝ) (S : Fin m → Finset ℕ) (Hterm : Fin m → QubitOp n),
    H = ∑ μ : Fin m, a μ • Hterm μ ∧
    (∀ μ, IsConcentratedString n k c κ (S μ) (Hterm μ)) ∧
    (∀ l ∈ Lattice n, ∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S μ), |a μ| ≤ d)

/-- Unfolding characterization of `IsConcentratedHam`. -/
lemma isConcentratedHam_iff {n k : ℕ} {c κ d : ℝ} {H : QubitOp n} :
    IsConcentratedHam n c κ k d H ↔
      ∃ (m : ℕ) (a : Fin m → ℝ) (S : Fin m → Finset ℕ) (Hterm : Fin m → QubitOp n),
        H = ∑ μ : Fin m, a μ • Hterm μ ∧
        (∀ μ, IsConcentratedString n k c κ (S μ) (Hterm μ)) ∧
        (∀ l ∈ Lattice n, ∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S μ), |a μ| ≤ d) :=
  Iff.rfl

/-- The zero Hamiltonian belongs to `H(c, κ, k, d)` whenever `0 ≤ d`. -/
lemma isConcentratedHam_zero {n k : ℕ} {c κ d : ℝ} (hd : 0 ≤ d) :
    IsConcentratedHam n c κ k d (0 : QubitOp n) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp, fun μ => μ.elim0, fun _ _ => by simpa using hd⟩

/-- Rescaling invariance of `IsConcentratedHam` (Appendix D, line 821):
`c ↦ g * c` and `d ↦ d / g ^ k` for `g > 0`. -/
lemma IsConcentratedHam.rescale {n k : ℕ} {c κ d g : ℝ} {H : QubitOp n}
    (hg : 0 < g) (hH : IsConcentratedHam n c κ k d H) :
    IsConcentratedHam n (g * c) κ k (d / g ^ k) H := by
  rcases hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  refine ⟨m, fun μ => a μ / g ^ k, S, fun μ => g ^ k • Hterm μ, ?_, fun μ => ?_, fun l hl => ?_⟩
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_smul, div_mul_cancel₀ _ (pow_pos hg k).ne']
  · rcases hstr μ with ⟨centers, factors, hlat, hS, hprod, hfac⟩
    refine ⟨centers, fun j => g • factors j, hlat, hS, ?_, fun j => ?_⟩
    · dsimp only
      rw [hprod]
      have hscale : ∀ {r : ℕ} (fs : Fin r → QubitOp n),
          g ^ r • (List.ofFn fs).prod = (List.ofFn fun j => g • fs j).prod := by
        intro r
        induction r with
        | zero => intro fs; simp
        | succ r ih =>
          intro fs
          rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, pow_succ',
            mul_smul, smul_mul_assoc, ← ih (fun j => fs j.succ), mul_smul_comm]
      exact hscale factors
    · simpa [abs_of_pos hg] using (hfac j).smul_real g
  · calc ∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S μ), |a μ / g ^ k|
        = (∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S μ), |a μ|) / g ^ k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun μ _ => by rw [abs_div, abs_of_pos (pow_pos hg k)]
      _ ≤ d / g ^ k := div_le_div_of_nonneg_right (hdeg l hl) (pow_pos hg k).le

/-- Monotonicity of `IsConcentratedHam` in `(c, κ, d)`. -/
lemma IsConcentratedHam.mono {n k : ℕ} {c c' κ κ' d d' : ℝ} {H : QubitOp n}
    (hc : 0 ≤ c) (hcc' : c ≤ c') (hκ : 0 < κ) (hκκ' : κ ≤ κ') (hdd' : d ≤ d')
    (hH : IsConcentratedHam n c κ k d H) : IsConcentratedHam n c' κ' k d' H := by
  rcases hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  exact ⟨m, a, S, Hterm, rfl, fun μ => (hstr μ).mono hc hcc' hκ hκκ',
    fun l hl => (hdeg l hl).trans hdd'⟩

/-- Padding locality of `IsConcentratedHam` from `k₁` to `k₂ ≥ k₁` when `1 ≤ k₁` and `1 ≤ c`. -/
lemma IsConcentratedHam.pad {n k₁ k₂ : ℕ} {c κ d : ℝ} {H : QubitOp n}
    (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hc : 1 ≤ c)
    (hH : IsConcentratedHam n c κ k₁ d H) : IsConcentratedHam n c κ k₂ d H := by
  rcases hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  exact ⟨m, a, S, Hterm, rfl, fun μ => (hstr μ).pad hk₁ hk hc, hdeg⟩

/-- Real scalar multiplication on `IsConcentratedHam` scales `d` by `|r|`. -/
lemma IsConcentratedHam.smul_real {n k : ℕ} {c κ d : ℝ} {H : QubitOp n} (r : ℝ)
    (hH : IsConcentratedHam n c κ k d H) : IsConcentratedHam n c κ k (|r| * d) (r • H) := by
  rcases hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  refine ⟨m, fun μ => r * a μ, S, Hterm, ?_, hstr, fun l hl => ?_⟩
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => (mul_smul r (a μ) (Hterm μ)).symm
  · calc ∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S μ), |r * a μ|
        = |r| * ∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S μ), |a μ| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => abs_mul r (a μ)
      _ ≤ |r| * d := mul_le_mul_of_nonneg_left (hdeg l hl) (abs_nonneg r)

/-- Complex scalar multiplication by a unit-modulus scalar (such as `-i`) preserves
`IsConcentratedHam` when `1 ≤ k`. -/
lemma IsConcentratedHam.smul_complex_unit {n k : ℕ} {c κ d : ℝ} {H : QubitOp n}
    (hk : 1 ≤ k) (z : ℂ) (hz : ‖z‖ = 1) (hH : IsConcentratedHam n c κ k d H) :
    IsConcentratedHam n c κ k d (z • H) := by
  rcases hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  refine ⟨m, a, S, fun μ => z • Hterm μ, ?_, fun μ => ?_, hdeg⟩
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => smul_comm z (a μ) (Hterm μ)
  · rcases hstr μ with ⟨centers, factors, hlat, hS, hprod, hfac⟩
    let i₀ : Fin k := ⟨0, hk⟩
    let factors' : Fin k → QubitOp n := fun j => if j = i₀ then z • factors j else factors j
    refine ⟨centers, factors', hlat, hS, ?_, fun j => ?_⟩
    · dsimp only
      rw [hprod]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← smul_mul_assoc]
      have h0 : (0 : Fin (k' + 1)) = i₀ := Fin.ext rfl
      have hsucc : ∀ j : Fin k', j.succ ≠ i₀ := fun j h => by
        have := congrArg Fin.val h; simp [i₀] at this
      simp only [factors', h0, ↓reduceIte, hsucc]
    · dsimp only [factors']
      split_ifs
      · simpa [hz] using (hfac j).smul_complex z
      · exact hfac j

/-- Addition of concentrated Hamiltonians adds their effective interaction degrees. -/
lemma IsConcentratedHam.add {n k : ℕ} {c κ d₁ d₂ : ℝ} {H₁ H₂ : QubitOp n}
    (h₁ : IsConcentratedHam n c κ k d₁ H₁) (h₂ : IsConcentratedHam n c κ k d₂ H₂) :
    IsConcentratedHam n c κ k (d₁ + d₂) (H₁ + H₂) := by
  rcases h₁ with ⟨m₁, a₁, S₁, Hterm₁, rfl, hstr₁, hdeg₁⟩
  rcases h₂ with ⟨m₂, a₂, S₂, Hterm₂, rfl, hstr₂, hdeg₂⟩
  let a : Fin (m₁ + m₂) → ℝ := Fin.addCases a₁ a₂
  let S : Fin (m₁ + m₂) → Finset ℕ := Fin.addCases S₁ S₂
  let Hterm : Fin (m₁ + m₂) → QubitOp n := Fin.addCases Hterm₁ Hterm₂
  refine ⟨m₁ + m₂, a, S, Hterm, ?_, fun μ => ?_, fun l hl => ?_⟩
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => by simp [a, Hterm]
    · refine Finset.sum_congr rfl fun μ _ => by simp [a, Hterm]
  · refine Fin.addCases (fun μ => ?_) (fun μ => ?_) μ
    · simpa [S, Hterm] using hstr₁ μ
    · simpa [S, Hterm] using hstr₂ μ
  · rw [Finset.sum_filter, Fin.sum_univ_add]
    have hL : (∑ μ : Fin m₁, if l ∈ S (Fin.castAdd m₂ μ) then |a (Fin.castAdd m₂ μ)| else 0) =
        ∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S₁ μ), |a₁ μ| := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun μ _ => by simp [a, S]
    have hR : (∑ μ : Fin m₂, if l ∈ S (Fin.natAdd m₁ μ) then |a (Fin.natAdd m₁ μ)| else 0) =
        ∑ μ ∈ Finset.univ.filter (fun μ => l ∈ S₂ μ), |a₂ μ| := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun μ _ => by simp [a, S]
    rw [hL, hR]
    exact add_le_add (hdeg₁ l hl) (hdeg₂ l hl)

/-- Finite sum of concentrated Hamiltonians adds their effective interaction degrees. -/
lemma isConcentratedHam_finset_sum {n k : ℕ} {ι : Type*} (s : Finset ι) {c κ : ℝ}
    (d : ι → ℝ) (H : ι → QubitOp n) (hd : ∀ x ∈ s, 0 ≤ d x)
    (hH : ∀ x ∈ s, IsConcentratedHam n c κ k (d x) (H x)) :
    IsConcentratedHam n c κ k (∑ x ∈ s, d x) (∑ x ∈ s, H x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isConcentratedHam_zero le_rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (hH x (Finset.mem_insert_self x s)).add
      (ih (fun y hy => hd y (Finset.mem_insert_of_mem hy))
        (fun y hy => hH y (Finset.mem_insert_of_mem hy)))

/-- Convexity of `H(c, κ, k, d)`. -/
lemma convex_isConcentratedHam (n k : ℕ) (c κ d : ℝ) :
    Convex ℝ {H : QubitOp n | IsConcentratedHam n c κ k d H} := by
  intro H₁ h₁ H₂ h₂ a b ha hb hab
  have h1' : IsConcentratedHam n c κ k (a * d) (a • H₁) := by
    simpa [abs_of_nonneg ha] using h₁.smul_real a
  have h2' : IsConcentratedHam n c κ k (b * d) (b • H₂) := by
    simpa [abs_of_nonneg hb] using h₂.smul_real b
  have hsum := h1'.add h2'
  have hd_eq : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
  rwa [hd_eq] at hsum

/-- Compactness of `H(c, κ, k, d)` for `0 ≤ c`, `0 < κ`, `1 ≤ k`,
proved via Tychonoff's theorem and Carathéodory's theorem (`IsCompact.convexHull`). -/
lemma isCompact_isConcentratedHam (n : ℕ) {c κ d : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hk : 1 ≤ k) :
    IsCompact {H : QubitOp n | IsConcentratedHam n c κ k d H} := by
  classical
  let ValidFinset : Finset (Finset ℕ) :=
    (Lattice n).powerset.filter fun X => X.Nonempty ∧ X.card ≤ k
  let ValidSupp := {X : Finset ℕ // X ∈ ValidFinset}
  let P : ValidSupp → Set (QubitOp n) := fun X =>
    {O : QubitOp n | IsConcentratedString n k c κ X.1 O}
  have hP_compact : ∀ X : ValidSupp, IsCompact (P X) := fun X => by
    let Surj : Finset (Fin k → Lattice n) :=
      Finset.univ.filter fun cs => Finset.univ.image (fun j => (cs j).1) = X.1
    let piece : (Fin k → Lattice n) → Set (QubitOp n) := fun cs =>
      (fun fs : Fin k → QubitOp n => (List.ofFn fs).prod) ''
        Set.univ.pi (fun j => {O : QubitOp n | IsConcentrated n (cs j).1 c κ O})
    have hP_eq : P X = ⋃ cs ∈ Surj, piece cs := by
      ext O
      simp only [P, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_true_left, piece, Surj, Finset.mem_filter, Finset.mem_univ, true_and,
        IsConcentratedString]
      constructor
      · rintro ⟨centers, factors, hlat, hS, rfl, hfac⟩
        refine ⟨fun j => ⟨centers j, hlat j⟩, hS.symm, factors, hfac, rfl⟩
      · rintro ⟨cs, hcs, factors, hfac, rfl⟩
        exact ⟨fun j => (cs j).1, factors, fun j => (cs j).2, hcs.symm, rfl, hfac⟩
    rw [hP_eq]
    refine Finset.isCompact_biUnion Surj fun cs _ => ?_
    have hpi : IsCompact (Set.univ.pi fun j =>
        {O : QubitOp n | IsConcentrated n (cs j).1 c κ O}) :=
      isCompact_univ_pi fun j => isCompact_isConcentrated n (cs j).1 hc hκ
    have hprod_cont : Continuous (fun fs : Fin k → QubitOp n => (List.ofFn fs).prod) := by
      have hgen : ∀ {r : ℕ}, Continuous (fun fs : Fin r → QubitOp n => (List.ofFn fs).prod) := by
        intro r
        induction r with
        | zero => simpa using continuous_const
        | succ r ih =>
          have hEq : (fun fs : Fin (r + 1) → QubitOp n => (List.ofFn fs).prod) =
              fun fs => fs 0 * (List.ofFn fun j : Fin r => fs j.succ).prod := by
            funext fs; simp [List.ofFn_succ]
          rw [hEq]
          exact (continuous_apply 0).mul (ih.comp (continuous_pi fun j => continuous_apply j.succ))
      exact hgen
    exact hpi.image hprod_cont
  let Q : ValidSupp → Set (QubitOp n) := fun X => convexHull ℝ (P X ∪ (fun O => -O) '' P X)
  have hQ_compact : ∀ X : ValidSupp, IsCompact (Q X) := fun X =>
    ((hP_compact X).union ((hP_compact X).image continuous_neg)).convexHull
  have hQ_zero : ∀ X : ValidSupp, (0 : QubitOp n) ∈ Q X := fun X => by
    have hX := (Finset.mem_filter.mp X.2).2
    have hXsub : X.1 ⊆ Lattice n := Finset.mem_powerset.mp (Finset.mem_filter.mp X.2).1
    rcases hX.1 with ⟨x₀, hx₀⟩
    let e := X.1.orderIsoOfFin rfl
    let centers : Fin k → ℕ := fun j =>
      if hj : j.1 < X.1.card then (e ⟨j.1, hj⟩).1 else x₀
    have h0P : (0 : QubitOp n) ∈ P X := by
      refine ⟨centers, fun _ => 0, fun j => ?_, ?_, ?_, fun j => isConcentrated_zero hc⟩
      · dsimp only [centers]
        split_ifs with hj
        · exact hXsub (e ⟨j.1, hj⟩).2
        · exact hXsub hx₀
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, centers]
        constructor
        · intro hx
          let idx := e.symm ⟨x, hx⟩
          refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hX.2⟩, ?_⟩
          simp only [idx.2, ↓reduceDIte]
          have hfin : (⟨idx.1, idx.2⟩ : Fin X.1.card) = idx := Fin.ext rfl
          rw [hfin]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
        · rintro ⟨j, rfl⟩
          split_ifs with hj
          · exact (e ⟨j.1, hj⟩).2
          · exact hx₀
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp [List.ofFn_succ]
    exact subset_convexHull ℝ _ (Or.inl h0P)
  let W : Set (ValidSupp → ℝ) :=
    {w | (∀ X, 0 ≤ w X) ∧ ∀ l ∈ Lattice n, ∑ X ∈ Finset.univ.filter (fun X : ValidSupp => l ∈ X.1),
      w X ≤ d}
  have hW_compact : IsCompact W := by
    have hcl1 : IsClosed {w : ValidSupp → ℝ | ∀ X, 0 ≤ w X} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun X => isClosed_le continuous_const (continuous_apply X)
    have hcl2 : IsClosed {w : ValidSupp → ℝ | ∀ l ∈ Lattice n,
        ∑ X ∈ Finset.univ.filter (fun X : ValidSupp => l ∈ X.1), w X ≤ d} := by
      have hEq : {w : ValidSupp → ℝ | ∀ l ∈ Lattice n,
          ∑ X ∈ Finset.univ.filter (fun X : ValidSupp => l ∈ X.1), w X ≤ d} =
          ⋂ l ∈ Lattice n, {w : ValidSupp → ℝ |
            ∑ X ∈ Finset.univ.filter (fun X : ValidSupp => l ∈ X.1), w X ≤ d} := by
        ext w; simp
      rw [hEq]
      refine isClosed_biInter fun l _ => isClosed_le ?_ continuous_const
      exact continuous_finset_sum_poly _ fun X _ => continuous_apply X
    have hsub : W ⊆ Set.univ.pi (fun _ : ValidSupp => Set.Icc 0 d) := by
      intro w hw X _
      refine ⟨hw.1 X, ?_⟩
      have hXne : X.1.Nonempty := (Finset.mem_filter.mp X.2).2.1
      have hXsub : X.1 ⊆ Lattice n := Finset.mem_powerset.mp (Finset.mem_filter.mp X.2).1
      rcases hXne with ⟨l, hlX⟩
      have hmem : X ∈ Finset.univ.filter (fun Y : ValidSupp => l ∈ Y.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlX⟩
      exact (Finset.single_le_sum (fun Y _ => hw.1 Y) hmem).trans (hw.2 l (hXsub hlX))
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (hcl1.inter hcl2) hsub
  let Φ : (ValidSupp → ℝ) × (ValidSupp → QubitOp n) → QubitOp n :=
    fun p => ∑ X : ValidSupp, p.1 X • p.2 X
  have hΦ_cont : Continuous Φ :=
    continuous_finset_sum_poly _ fun X _ =>
      ((continuous_apply X).comp continuous_fst).smul ((continuous_apply X).comp continuous_snd)
  have himage : Φ '' (W ×ˢ Set.univ.pi Q) = {H : QubitOp n | IsConcentratedHam n c κ k d H} := by
    ext H
    simp only [Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨w, Z⟩, ⟨hw, hZ⟩, rfl⟩
      have hexp : ∀ X : ValidSupp,
          ∃ (mX : ℕ) (aX : Fin mX → ℝ) (HX : Fin mX → QubitOp n),
            w X • Z X = ∑ μ : Fin mX, aX μ • HX μ ∧
            (∀ μ, IsConcentratedString n k c κ X.1 (HX μ)) ∧
            (∑ μ : Fin mX, |aX μ|) ≤ w X := by
        intro X
        have hZX : Z X ∈ convexHull ℝ (P X ∪ (fun O => -O) '' P X) := hZ X
        rw [convexHull_eq] at hZX
        rcases hZX with ⟨ι, s, lam, z, hlam0, hlam1, hzmem, hz_eq⟩
        let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
        have hsign : ∀ i : Fin s.card, ∃ (sgn : ℝ) (O : QubitOp n),
            |sgn| = 1 ∧ O ∈ P X ∧ z (e i).1 = sgn • O := fun i => by
          rcases hzmem (e i).1 (e i).2 with hpos | ⟨O, hOP, hneg⟩
          · exact ⟨1, z (e i).1, by norm_num, hpos, by simp⟩
          · exact ⟨-1, O, by norm_num, hOP, by simpa using hneg.symm⟩
        choose sgn O hsgn hOP hzO using hsign
        refine ⟨s.card, fun i => w X * lam (e i).1 * sgn i, O, ?_, hOP, ?_⟩
        · rw [← hz_eq, Finset.centerMass_eq_of_sum_1 _ _ hlam1, Finset.smul_sum]
          have hsum_e : (∑ i : Fin s.card, (w X * lam (e i).1 * sgn i) • O i) =
              ∑ x : s, w X • (lam x.1 • z x.1) := by
            rw [← Equiv.sum_comp e (fun x : s => w X • (lam x.1 • z x.1))]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hzO i, smul_smul, smul_smul, mul_assoc]
          rw [hsum_e, Finset.univ_eq_attach, Finset.sum_attach s (fun x => w X • (lam x • z x))]
        · calc ∑ i : Fin s.card, |w X * lam (e i).1 * sgn i|
              = w X * ∑ i : Fin s.card, lam (e i).1 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (hw.1 X),
                  abs_of_nonneg (hlam0 (e i).1 (e i).2), hsgn i, mul_one]
            _ = w X * ∑ x ∈ s, lam x := by
                congr 1
                rw [Equiv.sum_comp e (fun x : s => lam x.1), Finset.univ_eq_attach,
                  Finset.sum_attach s lam]
            _ = w X := by rw [hlam1, mul_one]
            _ ≤ w X := le_rfl
      choose mX aX HX hHX_eq hHX_str hHX_w using hexp
      let idx := Σ X : ValidSupp, Fin (mX X)
      let eIdx : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
      refine ⟨Fintype.card idx, fun j => aX (eIdx j).1 (eIdx j).2,
        fun j => (eIdx j).1.1, fun j => HX (eIdx j).1 (eIdx j).2, ?_,
        fun j => hHX_str (eIdx j).1 (eIdx j).2, fun l hl => ?_⟩
      · dsimp only [Φ]
        have hcomp : (∑ j : Fin (Fintype.card idx),
              aX (eIdx j).1 (eIdx j).2 • HX (eIdx j).1 (eIdx j).2) =
            ∑ p : idx, aX p.1 p.2 • HX p.1 p.2 :=
          Equiv.sum_comp eIdx (fun p : idx => aX p.1 p.2 • HX p.1 p.2)
        rw [hcomp, Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun X _ => hHX_eq X
      · rw [Finset.sum_filter]
        have hcomp : (∑ j : Fin (Fintype.card idx),
              if l ∈ (eIdx j).1.1 then |aX (eIdx j).1 (eIdx j).2| else 0) =
            ∑ p : idx, if l ∈ p.1.1 then |aX p.1 p.2| else 0 :=
          Equiv.sum_comp eIdx (fun p : idx => if l ∈ p.1.1 then |aX p.1 p.2| else 0)
        dsimp only
        rw [hcomp, Fintype.sum_sigma]
        calc ∑ X : ValidSupp, ∑ μ : Fin (mX X), (if l ∈ X.1 then |aX X μ| else 0)
            = ∑ X ∈ Finset.univ.filter (fun X : ValidSupp => l ∈ X.1),
                ∑ μ : Fin (mX X), |aX X μ| := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun X _ => ?_
              by_cases hlX : l ∈ X.1 <;> simp [hlX]
          _ ≤ ∑ X ∈ Finset.univ.filter (fun X : ValidSupp => l ∈ X.1), w X :=
              Finset.sum_le_sum fun X _ => hHX_w X
          _ ≤ d := hw.2 l hl
    · rintro ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
      have hSvalid : ∀ μ : Fin m, S μ ∈ ValidFinset := fun μ => by
        rcases hstr μ with ⟨centers, _, hlat, hS, _, _⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rw [hS, Finset.mem_image] at hx
          rcases hx with ⟨j, _, rfl⟩; exact hlat j
        · rw [hS]
          exact ⟨centers ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · rw [hS]
          exact Finset.card_image_le.trans (by simp)
      let w : ValidSupp → ℝ := fun X =>
        ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => S μ = X.1), |a μ|
      let Z : ValidSupp → QubitOp n := fun X =>
        if w X = 0 then 0
        else (w X)⁻¹ • ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => S μ = X.1), a μ • Hterm μ
      refine ⟨(w, Z), ⟨⟨fun X => ?_, fun l hl => ?_⟩, fun X => ?_⟩, ?_⟩
      · dsimp only [w]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · have hbi : ∑ X ∈ Finset.univ.filter (fun X : ValidSupp => l ∈ X.1), w X =
            ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => l ∈ S μ), |a μ| := by
          simp only [w, Finset.sum_filter]
          have hpush : (∑ X : ValidSupp, if l ∈ X.1 then ∑ μ : Fin m, if S μ = X.1 then |a μ| else 0
              else 0) =
              ∑ X : ValidSupp, ∑ μ : Fin m, if l ∈ X.1 ∧ S μ = X.1 then |a μ| else 0 := by
            refine Finset.sum_congr rfl fun X _ => ?_
            by_cases h : l ∈ X.1 <;> simp [h]
          rw [hpush, Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => ?_
          let Xμ : ValidSupp := ⟨S μ, hSvalid μ⟩
          rw [Finset.sum_eq_single Xμ]
          · simp [Xμ]
          · intro X _ hne
            have hSne : S μ ≠ X.1 := fun h => hne (Subtype.ext h.symm)
            simp [hSne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hbi]
        exact hdeg l hl
      · dsimp only [Z]
        split_ifs with hw0
        · exact hQ_zero X
        · have hw_pos : 0 < w X :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm hw0)
          let sX := Finset.univ.filter (fun μ : Fin m => S μ = X.1)
          have hsX_sum : ∑ μ ∈ sX, |a μ| / w X = 1 := by
            rw [← Finset.sum_div, div_self hw0]
          dsimp only [Q]
          rw [convexHull_eq]
          refine ⟨Fin m, sX, fun μ => |a μ| / w X,
            fun μ => if 0 ≤ a μ then Hterm μ else -Hterm μ,
            fun μ _ => div_nonneg (abs_nonneg _) hw_pos.le, hsX_sum, fun μ hμ => ?_, ?_⟩
          · have hSX : S μ = X.1 := (Finset.mem_filter.mp hμ).2
            have hPμ : Hterm μ ∈ P X := by
              dsimp only [P, Set.mem_ofPred_eq]; rw [← hSX]; exact hstr μ
            dsimp only
            split_ifs
            · exact Or.inl hPμ
            · exact Or.inr ⟨Hterm μ, hPμ, rfl⟩
          · rw [Finset.centerMass_eq_of_sum_1 _ _ hsX_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [smul_smul, div_eq_inv_mul]
            split_ifs with ha0
            · rw [abs_of_nonneg ha0]
            · push Not at ha0
              rw [abs_of_neg ha0, smul_neg, mul_neg, neg_smul, neg_neg]
      · dsimp only [Φ]
        have hstep : ∀ X : ValidSupp,
            w X • Z X = ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => S μ = X.1), a μ • Hterm μ := by
          intro X
          dsimp only [Z]
          split_ifs with hw0
          · rw [hw0, zero_smul]
            symm
            refine Finset.sum_eq_zero fun μ hμ => ?_
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hw0 μ hμ
            rw [abs_eq_zero.mp h0, zero_smul]
          · rw [smul_smul, mul_inv_cancel₀ hw0, one_smul]
        rw [Finset.sum_congr rfl fun X _ => hstep X]
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        let Xμ : ValidSupp := ⟨S μ, hSvalid μ⟩
        rw [Finset.sum_eq_single Xμ]
        · simp [Xμ]
        · intro X _ hne
          have hSne : S μ ≠ X.1 := fun h => hne (Subtype.ext h.symm)
          simp [hSne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [← himage]
  exact (hW_compact.prod (isCompact_univ_pi hQ_compact)).image hΦ_cont

/-- Interval-integral closure of `H(c, κ, k, d)`: if `F` is continuous on `[0, t]` (`t ≥ 0`)
and `F τ ∈ H(c, κ, k, d)` for every `τ ∈ [0, t]`, then `∫ τ in 0..t, F τ ∈ H(c, κ, k, t * d)`. -/
theorem isConcentratedHam_intervalIntegral {n k : ℕ} {c κ d t : ℝ} {F : ℝ → QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hk : 1 ≤ k) (ht : 0 ≤ t)
    (hF_cont : ContinuousOn F (Set.Icc 0 t))
    (hF_mem : ∀ τ ∈ Set.Icc (0 : ℝ) t, IsConcentratedHam n c κ k d (F τ)) :
    IsConcentratedHam n c κ k (t * d) (∫ τ in (0 : ℝ)..t, F τ) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [intervalIntegral.integral_same, zero_mul]
    exact isConcentratedHam_zero le_rfl
  · let s : Set (QubitOp n) := {H : QubitOp n | IsConcentratedHam n c κ k d H}
    have hs_conv : Convex ℝ s := convex_isConcentratedHam n k c κ d
    have hs_closed : IsClosed s := (isCompact_isConcentratedHam n hc hκ hk).isClosed
    have hvol_pos : MeasureTheory.volume (Set.Ioc (0 : ℝ) t) ≠ 0 := by
      rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr ht_pos).ne'
    have hvol_fin : MeasureTheory.volume (Set.Ioc (0 : ℝ) t) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hae : ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t)), F τ ∈ s := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact hF_mem τ ⟨hτ.1.le, hτ.2⟩
    have hint : MeasureTheory.IntegrableOn F (Set.Ioc (0 : ℝ) t) MeasureTheory.volume :=
      (hF_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have havg : (⨍ τ in Set.Ioc (0 : ℝ) t, F τ ∂MeasureTheory.volume) ∈ s :=
      hs_conv.set_average_mem hs_closed hvol_pos hvol_fin hae hint
    have havg_eq : (⨍ τ in Set.Ioc (0 : ℝ) t, F τ ∂MeasureTheory.volume) =
        t⁻¹ • ∫ τ in (0 : ℝ)..t, F τ := by
      rw [MeasureTheory.setAverage_eq, MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
    rw [havg_eq] at havg
    have hscaled := havg.smul_real t
    rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, abs_of_pos ht_pos] at hscaled
    exact hscaled

/-- Every geometrically local Hamiltonian with interaction range `χ` is a concentrated `1`-local
Hamiltonian in `H(exp (χ / κ), κ, 1, 1)` for any `κ > 0`
(Appendix D, `lem:geometrically-local-is-also-concentrated`). -/
theorem isConcentratedHam_of_isGeometricallyLocal {n χ : ℕ} {κ : ℝ} {B : QubitOp n}
    (hB : IsGeometricallyLocal n χ B) :
    IsConcentratedHam n (Real.exp ((χ : ℝ) / κ)) κ 1 1 B := by
  rcases isGeometricallyLocal_iff.mp hB with ⟨S, hB_term, rfl, hprop⟩
  let e : Fin n ≃ Lattice n :=
    { toFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mp i.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨n, fun _ => 1, fun j => {(e j).1}, fun j => hB_term (e j).1, ?_, fun j => ?_,
    fun l hl => ?_⟩
  · dsimp only
    simp only [one_smul]
    rw [Equiv.sum_comp e (fun x : Lattice n => hB_term x.1), Finset.univ_eq_attach,
      Finset.sum_attach (Lattice n) hB_term]
  · have hlat : (e j).1 ∈ Lattice n := (e j).2
    have hp := hprop (e j).1 hlat
    have hsub : S (e j).1 ⊆ ball n (e j).1 χ := fun x hx =>
      mem_ball.mpr ⟨Finset.mem_range.mp (hp.2.2.1 hx),
        Nat.dist_comm x (e j).1 ▸ hp.2.2.2.2.1 x hx (e j).1 hp.2.2.2.1⟩
    have hsupp : SupportedOn n (ball n (e j).1 χ) (hB_term (e j).1) :=
      hp.2.2.2.2.2.mono hsub (ball_subset_lattice n (e j).1 χ)
    have hconc : IsConcentrated n (e j).1 (Real.exp ((χ : ℝ) / κ)) κ (hB_term (e j).1) := by
      simpa using isConcentrated_of_supportedOn_ball zero_le_one hsupp hp.2.1
    refine ⟨fun _ => (e j).1, fun _ => hB_term (e j).1, fun _ => hlat, ?_, ?_, fun _ => hconc⟩
    · ext x; simp
    · simp [List.ofFn_succ]
  · have hfilt : (Finset.univ.filter fun j : Fin n => l ∈ ({(e j).1} : Finset ℕ)) =
        {e.symm ⟨l, hl⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact e.injective (Subtype.ext h.symm)
      · intro h; rw [h]; simp [e]
    rw [hfilt, Finset.sum_singleton]
    norm_num

/-- Norm bound for concentrated `k`-local Hamiltonians (Appendix D, `lem:norm-of-concentrated-H`):
if `H ∈ H(c, κ, k, d)` on `n` qubits with `0 ≤ c`, `0 < κ`, `1 ≤ k`, then
`‖H‖ ≤ c^k * (κ + 1)^k * n * d`. -/
theorem norm_le_of_isConcentratedHam {n k : ℕ} {c κ d : ℝ} {H : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hk : 1 ≤ k) (hH : IsConcentratedHam n c κ k d H) :
    ‖H‖ ≤ c ^ k * (κ + 1) ^ k * (n : ℝ) * d := by
  rcases hH with ⟨m, a, S, Hterm, rfl, hstr, hdeg⟩
  have hS_ne : ∀ μ : Fin m, ∃ l ∈ Lattice n, l ∈ S μ := fun μ => by
    rcases hstr μ with ⟨centers, _, hlat, hS, _, _⟩
    exact ⟨centers ⟨0, hk⟩, hlat _, by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsum_a : ∑ μ : Fin m, |a μ| ≤ (n : ℝ) * d := by
    calc ∑ μ : Fin m, |a μ|
        ≤ ∑ μ : Fin m, ∑ l ∈ Lattice n, if l ∈ S μ then |a μ| else 0 := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rcases hS_ne μ with ⟨l₀, hl₀, hl₀S⟩
          calc |a μ| = if l₀ ∈ S μ then |a μ| else 0 := by simp [hl₀S]
            _ ≤ ∑ l ∈ Lattice n, if l ∈ S μ then |a μ| else 0 :=
                Finset.single_le_sum (f := fun l => if l ∈ S μ then |a μ| else 0)
                  (fun l _ => by split_ifs <;> positivity) hl₀
      _ = ∑ l ∈ Lattice n, ∑ μ ∈ Finset.univ.filter (fun μ : Fin m => l ∈ S μ), |a μ| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _l ∈ Lattice n, d := Finset.sum_le_sum hdeg
      _ = (n : ℝ) * d := by rw [Finset.sum_const, card_lattice, nsmul_eq_mul]
  calc ‖∑ μ : Fin m, a μ • Hterm μ‖
      ≤ ∑ μ : Fin m, ‖a μ • Hterm μ‖ := norm_sum_le _ _
    _ ≤ ∑ μ : Fin m, |a μ| * (c * (1 + κ)) ^ k := by
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hstr μ).norm_le hc hκ) (abs_nonneg _)
    _ = (c * (1 + κ)) ^ k * ∑ μ : Fin m, |a μ| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ (c * (1 + κ)) ^ k * ((n : ℝ) * d) := mul_le_mul_of_nonneg_left hsum_a (by positivity)
    _ = c ^ k * (κ + 1) ^ k * (n : ℝ) * d := by rw [mul_pow]; ring

/-- Chain rule for the commutator of two finite matrix products (Appendix D, main.tex:L870). -/
private lemma lie_prod_ofFn {n k₁ k₂ : ℕ} (f : Fin k₁ → QubitOp n) (g : Fin k₂ → QubitOp n) :
    ⁅(List.ofFn f).prod, (List.ofFn g).prod⁆ =
      ∑ u : Fin k₁, ∑ v : Fin k₂,
        ((List.ofFn f).take u.1).prod * ((List.ofFn g).take v.1).prod *
          ⁅f u, g v⁆ *
        ((List.ofFn g).drop (v.1 + 1)).prod * ((List.ofFn f).drop (u.1 + 1)).prod := by
  have hleft : ∀ {r : ℕ} (fs : Fin r → QubitOp n) (Y : QubitOp n),
      ⁅(List.ofFn fs).prod, Y⁆ =
        ∑ u : Fin r,
          ((List.ofFn fs).take u.1).prod * ⁅fs u, Y⁆ * ((List.ofFn fs).drop (u.1 + 1)).prod := by
    intro r
    induction r with
    | zero => intro fs Y; simp [Ring.lie_def]
    | succ r ih =>
      intro fs Y
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
      have hsplit : ⁅fs 0 * (List.ofFn fun i : Fin r => fs i.succ).prod, Y⁆ =
          ⁅fs 0, Y⁆ * (List.ofFn fun i : Fin r => fs i.succ).prod +
          fs 0 * ⁅(List.ofFn fun i : Fin r => fs i.succ).prod, Y⁆ := by
        simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
      rw [hsplit, ih (fun i => fs i.succ) Y, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons,
          List.prod_cons, mul_assoc]
  have hright : ∀ {r : ℕ} (X : QubitOp n) (gs : Fin r → QubitOp n),
      ⁅X, (List.ofFn gs).prod⁆ =
        ∑ v : Fin r,
          ((List.ofFn gs).take v.1).prod * ⁅X, gs v⁆ * ((List.ofFn gs).drop (v.1 + 1)).prod := by
    intro r
    induction r with
    | zero => intro X gs; simp [Ring.lie_def]
    | succ r ih =>
      intro X gs
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
      have hsplit : ⁅X, gs 0 * (List.ofFn fun j : Fin r => gs j.succ).prod⁆ =
          ⁅X, gs 0⁆ * (List.ofFn fun j : Fin r => gs j.succ).prod +
          gs 0 * ⁅X, (List.ofFn fun j : Fin r => gs j.succ).prod⁆ := by
        simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
      rw [hsplit, ih X (fun j => gs j.succ), Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun v _ => ?_
        simp only [Fin.val_succ, List.take_succ_cons, List.drop_succ_cons,
          List.prod_cons, mul_assoc]
  rw [hleft]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hright, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => by simp only [mul_assoc]

/-- Pairwise list-append helper preserving elementwise predicates across matched lists. -/
private lemma forall_getElem_append {α β : Type*} {P : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : ∀ (i : ℕ) (ha : i < a₁.length) (hb : i < b₁.length), P a₁[i] b₁[i])
    (h₂ : ∀ (i : ℕ) (ha : i < a₂.length) (hb : i < b₂.length), P a₂[i] b₂[i])
    (hl₁ : a₁.length = b₁.length) (hl₂ : a₂.length = b₂.length) :
    ∀ (i : ℕ) (ha : i < (a₁ ++ a₂).length) (hb : i < (b₁ ++ b₂).length),
      P (a₁ ++ a₂)[i] (b₁ ++ b₂)[i] := by
  intro i ha hb
  rw [List.getElem_append, List.getElem_append]
  by_cases hi : i < a₁.length
  · have hi' : i < b₁.length := hl₁ ▸ hi
    simp only [hi, hi', ↓reduceDIte]
    exact h₁ i hi hi'
  · have hi' : ¬ i < b₁.length := fun h => hi (hl₁ ▸ h)
    simp only [hi, hi', ↓reduceDIte]
    have hidx : i - a₁.length = i - b₁.length := by omega
    convert h₂ (i - a₁.length) (by simp at ha; omega) (by simp at hb; omega) using 1
    simp [hidx]

/-- Helper assembling a `(k₁ + k₂)`-element list product from take/middle/drop slices into an
`IsConcentratedString` with center set `S₁ ∪ S₂`. -/
private lemma isConcentratedString_chain_term {n k₁ k₂ : ℕ} {c κ : ℝ}
    {cs₁ : Fin k₁ → ℕ} {fs₁ : Fin k₁ → QubitOp n}
    {cs₂ : Fin k₂ → ℕ} {fs₂ : Fin k₂ → QubitOp n}
    (hlat₁ : ∀ j, cs₁ j ∈ Lattice n) (hlat₂ : ∀ j, cs₂ j ∈ Lattice n)
    (hfac₁ : ∀ j, IsConcentrated n (cs₁ j) c κ (fs₁ j))
    (hfac₂ : ∀ j, IsConcentrated n (cs₂ j) c κ (fs₂ j))
    (u : Fin k₁) (v : Fin k₂) {X Y : QubitOp n} {cX cY : ℕ}
    (hpair : (cX = cs₁ u ∧ cY = cs₂ v) ∨ (cX = cs₂ v ∧ cY = cs₁ u))
    (hX : IsConcentrated n cX c κ X) (hY : IsConcentrated n cY c κ Y) :
    IsConcentratedString n (k₁ + k₂) c κ
      (Finset.univ.image cs₁ ∪ Finset.univ.image cs₂)
      (((List.ofFn fs₁).take u.1).prod * ((List.ofFn fs₂).take v.1).prod *
        (X * Y) *
        ((List.ofFn fs₂).drop (v.1 + 1)).prod * ((List.ofFn fs₁).drop (u.1 + 1)).prod) := by
  let Lc : List ℕ :=
    (List.ofFn cs₁).take u.1 ++ (List.ofFn cs₂).take v.1 ++ [cX, cY] ++
      (List.ofFn cs₂).drop (v.1 + 1) ++ (List.ofFn cs₁).drop (u.1 + 1)
  let Lf : List (QubitOp n) :=
    (List.ofFn fs₁).take u.1 ++ (List.ofFn fs₂).take v.1 ++ [X, Y] ++
      (List.ofFn fs₂).drop (v.1 + 1) ++ (List.ofFn fs₁).drop (u.1 + 1)
  have hlen_c : Lc.length = k₁ + k₂ := by
    simp only [Lc, List.length_append, List.length_take, List.length_drop, List.length_ofFn,
      List.length_cons, List.length_nil]
    have hu := u.2; have hv := v.2; omega
  have hlen_f : Lf.length = k₁ + k₂ := by
    simp only [Lf, List.length_append, List.length_take, List.length_drop, List.length_ofFn,
      List.length_cons, List.length_nil]
    have hu := u.2; have hv := v.2; omega
  let centers : Fin (k₁ + k₂) → ℕ := fun j => Lc[j.1]'(by omega)
  let factors : Fin (k₁ + k₂) → QubitOp n := fun j => Lf[j.1]'(by omega)
  have hLc_eq : List.ofFn centers = Lc :=
    List.ext_getElem (by simp [hlen_c]) fun idx _ _ => by simp [centers]
  have hLf_eq : List.ofFn factors = Lf :=
    List.ext_getElem (by simp [hlen_f]) fun idx _ _ => by simp [factors]
  have hmem_iff : ∀ x : ℕ, x ∈ Lc ↔ x ∈ Finset.univ.image cs₁ ∪ Finset.univ.image cs₂ := by
    intro x
    have hsplit1 : List.ofFn cs₁ =
        (List.ofFn cs₁).take u.1 ++ [cs₁ u] ++ (List.ofFn cs₁).drop (u.1 + 1) := by
      have h1 := List.take_append_drop u.1 (List.ofFn cs₁)
      have h2 : (List.ofFn cs₁).drop u.1 = cs₁ u :: (List.ofFn cs₁).drop (u.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp)]; simp
      conv_lhs => rw [← h1, h2]
      simp [List.append_assoc]
    have hsplit2 : List.ofFn cs₂ =
        (List.ofFn cs₂).take v.1 ++ [cs₂ v] ++ (List.ofFn cs₂).drop (v.1 + 1) := by
      have h1 := List.take_append_drop v.1 (List.ofFn cs₂)
      have h2 : (List.ofFn cs₂).drop v.1 = cs₂ v :: (List.ofFn cs₂).drop (v.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp)]; simp
      conv_lhs => rw [← h1, h2]
      simp [List.append_assoc]
    have hpair_mem : x ∈ ([cX, cY] : List ℕ) ↔ x = cs₁ u ∨ x = cs₂ v := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp [or_comm]
    simp only [Lc, List.mem_append, hpair_mem, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    have hmem1 : x ∈ List.ofFn cs₁ ↔ ∃ i, cs₁ i = x := by simp [List.mem_ofFn]
    have hmem2 : x ∈ List.ofFn cs₂ ↔ ∃ j, cs₂ j = x := by simp [List.mem_ofFn]
    conv_rhs => rw [← hmem1, ← hmem2, hsplit1, hsplit2]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((((h | h) | (h | h)) | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
    · rintro (((h | h) | h) | ((h | h) | h))
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inr h)
  refine ⟨centers, factors, fun j => ?_, ?_, ?_, fun j => ?_⟩
  · have hm : centers j ∈ Lc := List.getElem_mem _
    rw [hmem_iff] at hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩; rw [← hi]; exact hlat₁ i
    · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩; rw [← hi]; exact hlat₂ i
  · ext x
    have : x ∈ Finset.univ.image centers ↔ x ∈ List.ofFn centers := by simp [List.mem_ofFn]
    rw [this, hLc_eq, hmem_iff]
  · rw [hLf_eq]
    simp [Lf, List.prod_append, mul_assoc]
  · -- Assemble elementwise `IsConcentrated` across the 5 list segments via `forall_getElem_append`
    have hseg1 : ∀ (i : ℕ) (ha : i < ((List.ofFn cs₁).take u.1).length)
        (hb : i < ((List.ofFn fs₁).take u.1).length),
        IsConcentrated n ((List.ofFn cs₁).take u.1)[i] c κ
        ((List.ofFn fs₁).take u.1)[i] := fun i ha hb => by
      simp only [List.getElem_take, List.getElem_ofFn]; exact hfac₁ _
    have hseg2 : ∀ (i : ℕ) (ha : i < ((List.ofFn cs₂).take v.1).length)
        (hb : i < ((List.ofFn fs₂).take v.1).length),
        IsConcentrated n ((List.ofFn cs₂).take v.1)[i] c κ
        ((List.ofFn fs₂).take v.1)[i] := fun i ha hb => by
      simp only [List.getElem_take, List.getElem_ofFn]; exact hfac₂ _
    have hseg3 : ∀ (i : ℕ) (ha : i < ([cX, cY] : List ℕ).length)
        (hb : i < ([X, Y] : List (QubitOp n)).length),
        IsConcentrated n ([cX, cY] : List ℕ)[i] c κ
        ([X, Y] : List (QubitOp n))[i] := fun i ha hb => by
      cases i with
      | zero => exact hX
      | succ i =>
        cases i with
        | zero => exact hY
        | succ i => simp at ha
    have hseg4 : ∀ (i : ℕ) (ha : i < ((List.ofFn cs₂).drop (v.1 + 1)).length)
        (hb : i < ((List.ofFn fs₂).drop (v.1 + 1)).length),
        IsConcentrated n ((List.ofFn cs₂).drop (v.1 + 1))[i] c κ
        ((List.ofFn fs₂).drop (v.1 + 1))[i] := fun i ha hb => by
      simp only [List.getElem_drop, List.getElem_ofFn]; exact hfac₂ _
    have hseg5 : ∀ (i : ℕ) (ha : i < ((List.ofFn cs₁).drop (u.1 + 1)).length)
        (hb : i < ((List.ofFn fs₁).drop (u.1 + 1)).length),
        IsConcentrated n ((List.ofFn cs₁).drop (u.1 + 1))[i] c κ
        ((List.ofFn fs₁).drop (u.1 + 1))[i] := fun i ha hb => by
      simp only [List.getElem_drop, List.getElem_ofFn]; exact hfac₁ _
    have h12 := forall_getElem_append (P := fun x y => IsConcentrated n x c κ y)
      hseg1 hseg2 (by simp) (by simp)
    have h123 := forall_getElem_append (P := fun x y => IsConcentrated n x c κ y)
      h12 hseg3 (by simp) (by simp)
    have h1234 := forall_getElem_append (P := fun x y => IsConcentrated n x c κ y)
      h123 hseg4 (by simp) (by simp)
    have hall := forall_getElem_append (P := fun x y => IsConcentrated n x c κ y)
      h1234 hseg5 (by simp) (by simp)
    exact hall j.1 (hlen_c.symm ▸ j.2) (hlen_f.symm ▸ j.2)

/-- Commutator of two concentrated Hamiltonians (Appendix D, `lem:commutator-between-H-K`,
verbatim constants): if `H ∈ H(c, κ, k₁, d₁)` and `K ∈ H(c, κ, k₂, d₂)` with `0 ≤ c`, `0 < κ`,
`1 ≤ k₁`, `1 ≤ k₂`, then `[H, K] ∈ H(c', 2κ, k₁ + k₂, d₁ * d₂)` where
`c' = c * (8 * (4κ + 1) * k₁ * k₂) ^ (1 / (k₁ + k₂))`. -/
theorem isConcentratedHam_lie {n k₁ k₂ : ℕ} {c κ d₁ d₂ : ℝ} {H K : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hH : IsConcentratedHam n c κ k₁ d₁ H) (hK : IsConcentratedHam n c κ k₂ d₂ K) :
    IsConcentratedHam n
      (c * (8 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ)) ^ ((1 : ℝ) / ((k₁ + k₂ : ℕ) : ℝ)))
      (2 * κ) (k₁ + k₂) (d₁ * d₂) ⁅H, K⁆ := by
  let D : ℝ := 8 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ)
  have hD_pos : 0 < D := by
    have hk1 : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
    have hk2 : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
    dsimp only [D]; positivity
  have hunscaled : IsConcentratedHam n c (2 * κ) (k₁ + k₂) (D * (d₁ * d₂)) ⁅H, K⁆ := by
    rcases hH with ⟨m₁, a, S₁, Hterm, rfl, hstr₁, hdeg₁⟩
    rcases hK with ⟨m₂, b, S₂, Kterm, rfl, hstr₂, hdeg₂⟩
    choose cs₁ fs₁ hlat₁ hS₁ hprod₁ hfac₁ using hstr₁
    choose cs₂ fs₂ hlat₂ hS₂ hprod₂ hfac₂ using hstr₂
    have hdecomp : ∀ (μ : Fin m₁) (ν : Fin m₂) (u : Fin k₁) (v : Fin k₂),
        ∃ (β : Fin 2 → ℝ) (Ah Bh : Fin 2 → QubitOp n),
          ⁅fs₁ μ u, fs₂ ν v⁆ = ∑ ℓ : Fin 2, β ℓ • (Ah ℓ * Bh ℓ - Bh ℓ * Ah ℓ) ∧
          (∀ ℓ, IsConcentrated n (cs₁ μ u) c (2 * κ) (Ah ℓ)) ∧
          (∀ ℓ, IsConcentrated n (cs₂ ν v) c (2 * κ) (Bh ℓ)) ∧
          (∑ ℓ : Fin 2, 2 * |β ℓ|) ≤
            2 * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) :=
      fun μ ν u v => lem_comm_decomposition hc hκ (hfac₁ μ u) (hfac₂ ν v)
    choose β Ah Bh hβ_eq hAh hBh hβ_w using hdecomp
    let Idx := Fin m₁ × Fin m₂ × Fin k₁ × Fin k₂ × Fin 2 × Bool
    let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
    let coeff : Idx → ℝ := fun ⟨μ, ν, u, v, ℓ, ord⟩ =>
      a μ * b ν * (if ord then β μ ν u v ℓ else -β μ ν u v ℓ)
    let supp : Idx → Finset ℕ := fun ⟨μ, ν, _, _, _, _⟩ => S₁ μ ∪ S₂ ν
    let term : Idx → QubitOp n := fun ⟨μ, ν, u, v, ℓ, ord⟩ =>
      ((List.ofFn (fs₁ μ)).take u.1).prod * ((List.ofFn (fs₂ ν)).take v.1).prod *
        (if ord then Ah μ ν u v ℓ * Bh μ ν u v ℓ else Bh μ ν u v ℓ * Ah μ ν u v ℓ) *
      ((List.ofFn (fs₂ ν)).drop (v.1 + 1)).prod * ((List.ofFn (fs₁ μ)).drop (u.1 + 1)).prod
    refine ⟨Fintype.card Idx, fun i => coeff (eIdx i), fun i => supp (eIdx i),
      fun i => term (eIdx i), ?_, fun i => ?_, fun l hl => ?_⟩
    · have hcomp : (∑ i : Fin (Fintype.card Idx), coeff (eIdx i) • term (eIdx i)) =
          ∑ τ : Idx, coeff τ • term τ :=
        Equiv.sum_comp eIdx (fun τ : Idx => coeff τ • term τ)
      dsimp only
      rw [hcomp]
      have hlie_sum : ⁅∑ μ : Fin m₁, a μ • Hterm μ, ∑ ν : Fin m₂, b ν • Kterm ν⁆ =
          ∑ μ : Fin m₁, ∑ ν : Fin m₂, (a μ * b ν) • ⁅Hterm μ, Kterm ν⁆ := by
        rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          smul_smul, smul_smul, mul_comm (b ν) (a μ), ← smul_sub]
      rw [hlie_sum]
      simp only [Idx, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hprod₁ μ, hprod₂ ν, lie_prod_ofFn, Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hβ_eq μ ν u v]
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Fintype.sum_bool]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      dsimp only [coeff, term]
      simp only [↓reduceIte, Bool.false_eq_true, mul_neg, neg_smul, smul_mul_assoc,
        mul_smul_comm, smul_smul, sub_eq_add_neg, mul_add, add_mul, smul_add,
        neg_mul, smul_neg]
    · dsimp only
      rcases eIdx i with ⟨μ, ν, u, v, ℓ, ord⟩
      dsimp only [supp, term]
      rw [hS₁ μ, hS₂ ν]
      have hf1' : ∀ j, IsConcentrated n (cs₁ μ j) c (2 * κ) (fs₁ μ j) :=
        fun j => (hfac₁ μ j).mono hc le_rfl hκ (by linarith)
      have hf2' : ∀ j, IsConcentrated n (cs₂ ν j) c (2 * κ) (fs₂ ν j) :=
        fun j => (hfac₂ ν j).mono hc le_rfl hκ (by linarith)
      cases ord
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isConcentratedString_chain_term (hlat₁ μ) (hlat₂ ν) hf1' hf2' u v
          (Or.inr ⟨rfl, rfl⟩) (hBh μ ν u v ℓ) (hAh μ ν u v ℓ)
      · simp only [↓reduceIte]
        exact isConcentratedString_chain_term (hlat₁ μ) (hlat₂ ν) hf1' hf2' u v
          (Or.inl ⟨rfl, rfl⟩) (hAh μ ν u v ℓ) (hBh μ ν u v ℓ)
    · rw [Finset.sum_filter]
      have hcomp : (∑ i : Fin (Fintype.card Idx),
            if l ∈ supp (eIdx i) then |coeff (eIdx i)| else 0) =
          ∑ τ : Idx, if l ∈ supp τ then |coeff τ| else 0 :=
        Equiv.sum_comp eIdx (fun τ : Idx => if l ∈ supp τ then |coeff τ| else 0)
      dsimp only
      rw [hcomp]
      have hinner : ∀ μ ν u v,
          (∑ ℓ : Fin 2, ∑ ord : Bool, |coeff (μ, ν, u, v, ℓ, ord)|) ≤
            2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) := by
        intro μ ν u v
        have h1 : (∑ ℓ : Fin 2, ∑ ord : Bool, |coeff (μ, ν, u, v, ℓ, ord)|) =
            |a μ| * |b ν| * ∑ ℓ : Fin 2, 2 * |β μ ν u v ℓ| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          simp only [Fintype.sum_bool, coeff, ↓reduceIte, Bool.false_eq_true, abs_mul, abs_neg]
          ring
        rw [h1]
        calc |a μ| * |b ν| * (∑ ℓ : Fin 2, 2 * |β μ ν u v ℓ|)
            ≤ |a μ| * |b ν| *
                (2 * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))) :=
              mul_le_mul_of_nonneg_left (hβ_w μ ν u v) (by positivity)
          _ = 2 * |a μ| * |b ν| *
                Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) := by ring
      have hlat_sum : ∀ i₀ : ℕ,
          2 * ∑ j ∈ Lattice n, Real.exp (-(Nat.dist i₀ j : ℝ) / (4 * κ)) ≤ 4 * (4 * κ + 1) := by
        intro i₀
        have h := sum_lattice_exp_neg_dist_le n i₀ (show 0 < 4 * κ by linarith)
        linarith
      have hsum_ν : ∀ μ u v,
          (∑ ν : Fin m₂, 2 * |a μ| * |b ν| *
            Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))) ≤
            4 * (4 * κ + 1) * |a μ| * d₂ := by
        intro μ u v
        have hfiber : (∑ ν : Fin m₂, 2 * |a μ| * |b ν| *
              Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))) =
            ∑ j ∈ Lattice n,
              (2 * |a μ| * Real.exp (-(Nat.dist (cs₁ μ u) j : ℝ) / (4 * κ))) *
                ∑ ν ∈ Finset.univ.filter (fun ν : Fin m₂ => cs₂ ν v = j), |b ν| := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Lattice n)
            (g := fun ν => cs₂ ν v) (fun ν _ => hlat₂ ν v)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν hν => ?_
          rw [(Finset.mem_filter.mp hν).2]; ring
        rw [hfiber]
        calc ∑ j ∈ Lattice n,
              (2 * |a μ| * Real.exp (-(Nat.dist (cs₁ μ u) j : ℝ) / (4 * κ))) *
                ∑ ν ∈ Finset.univ.filter (fun ν : Fin m₂ => cs₂ ν v = j), |b ν|
            ≤ ∑ j ∈ Lattice n,
                (2 * |a μ| * Real.exp (-(Nat.dist (cs₁ μ u) j : ℝ) / (4 * κ))) * d₂ := by
              refine Finset.sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsub : (Finset.univ.filter fun ν : Fin m₂ => cs₂ ν v = j) ⊆
                  (Finset.univ.filter fun ν : Fin m₂ => j ∈ S₂ ν) := fun ν hν => by
                rw [Finset.mem_filter] at hν ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [hS₂ ν, ← hν.2]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
                (hdeg₂ j hj)
          _ = |a μ| * d₂ * (2 * ∑ j ∈ Lattice n,
                Real.exp (-(Nat.dist (cs₁ μ u) j : ℝ) / (4 * κ))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ |a μ| * d₂ * (4 * (4 * κ + 1)) :=
              mul_le_mul_of_nonneg_left (hlat_sum (cs₁ μ u)) (by positivity)
          _ = 4 * (4 * κ + 1) * |a μ| * d₂ := by ring
      have hsum_μ : ∀ ν u v,
          (∑ μ : Fin m₁, 2 * |a μ| * |b ν| *
            Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))) ≤
            4 * (4 * κ + 1) * |b ν| * d₁ := by
        intro ν u v
        have hfiber : (∑ μ : Fin m₁, 2 * |a μ| * |b ν| *
              Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))) =
            ∑ i₀ ∈ Lattice n,
              (2 * |b ν| * Real.exp (-(Nat.dist (cs₂ ν v) i₀ : ℝ) / (4 * κ))) *
                ∑ μ ∈ Finset.univ.filter (fun μ : Fin m₁ => cs₁ μ u = i₀), |a μ| := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Lattice n)
            (g := fun μ => cs₁ μ u) (fun μ _ => hlat₁ μ u)]
          refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [(Finset.mem_filter.mp hμ).2, Nat.dist_comm]; ring
        rw [hfiber]
        calc ∑ i₀ ∈ Lattice n,
              (2 * |b ν| * Real.exp (-(Nat.dist (cs₂ ν v) i₀ : ℝ) / (4 * κ))) *
                ∑ μ ∈ Finset.univ.filter (fun μ : Fin m₁ => cs₁ μ u = i₀), |a μ|
            ≤ ∑ i₀ ∈ Lattice n,
                (2 * |b ν| * Real.exp (-(Nat.dist (cs₂ ν v) i₀ : ℝ) / (4 * κ))) * d₁ := by
              refine Finset.sum_le_sum fun i₀ hi₀ =>
                mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsub : (Finset.univ.filter fun μ : Fin m₁ => cs₁ μ u = i₀) ⊆
                  (Finset.univ.filter fun μ : Fin m₁ => i₀ ∈ S₁ μ) := fun μ hμ => by
                rw [Finset.mem_filter] at hμ ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                rw [hS₁ μ, ← hμ.2]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
                (hdeg₁ i₀ hi₀)
          _ = |b ν| * d₁ * (2 * ∑ i₀ ∈ Lattice n,
                Real.exp (-(Nat.dist (cs₂ ν v) i₀ : ℝ) / (4 * κ))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i₀ _ => by ring
          _ ≤ |b ν| * d₁ * (4 * (4 * κ + 1)) :=
              mul_le_mul_of_nonneg_left (hlat_sum (cs₂ ν v)) (by positivity)
          _ = 4 * (4 * κ + 1) * |b ν| * d₁ := by ring
      simp only [Idx, Fintype.sum_prod_type, supp]
      have hsplit_ind : ∀ μ ν,
          (∑ u : Fin k₁, ∑ v : Fin k₂, ∑ ℓ : Fin 2, ∑ ord : Bool,
            if l ∈ S₁ μ ∪ S₂ ν then |coeff (μ, ν, u, v, ℓ, ord)| else 0) ≤
          (if l ∈ S₁ μ then ∑ u : Fin k₁, ∑ v : Fin k₂,
              2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
            else 0) +
          (if l ∈ S₂ ν then ∑ u : Fin k₁, ∑ v : Fin k₂,
              2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
            else 0) := by
        intro μ ν
        have hpos : ∀ u v, 0 ≤ 2 * |a μ| * |b ν| *
            Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) := fun _ _ => by positivity
        have hle_uv : (∑ u : Fin k₁, ∑ v : Fin k₂, ∑ ℓ : Fin 2, ∑ ord : Bool,
              |coeff (μ, ν, u, v, ℓ, ord)|) ≤
            ∑ u : Fin k₁, ∑ v : Fin k₂,
              2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hinner μ ν u v
        by_cases hl1 : l ∈ S₁ μ <;> by_cases hl2 : l ∈ S₂ ν
        · have hun : l ∈ S₁ μ ∪ S₂ ν := Finset.mem_union_left _ hl1
          simp only [hun, hl1, hl2, ↓reduceIte]
          have hnn : 0 ≤ ∑ u : Fin k₁, ∑ v : Fin k₂,
              2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) :=
            Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hpos u v
          linarith
        · have hun : l ∈ S₁ μ ∪ S₂ ν := Finset.mem_union_left _ hl1
          simpa [hun, hl1, hl2] using hle_uv
        · have hun : l ∈ S₁ μ ∪ S₂ ν := Finset.mem_union_right _ hl2
          simpa [hun, hl1, hl2] using hle_uv
        · have hun : l ∉ S₁ μ ∪ S₂ ν := by simp [hl1, hl2]
          simp [hun, hl1, hl2]
      have hpart1 : (∑ μ : Fin m₁, ∑ ν : Fin m₂,
            if l ∈ S₁ μ then ∑ u : Fin k₁, ∑ v : Fin k₂,
              2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
            else 0) ≤ 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * (d₁ * d₂) := by
        calc ∑ μ : Fin m₁, ∑ ν : Fin m₂,
              (if l ∈ S₁ μ then ∑ u : Fin k₁, ∑ v : Fin k₂,
                2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
              else 0)
            = ∑ μ ∈ Finset.univ.filter (fun μ : Fin m₁ => l ∈ S₁ μ),
                ∑ u : Fin k₁, ∑ v : Fin k₂, ∑ ν : Fin m₂,
                  2 * |a μ| * |b ν| *
                    Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun μ _ => ?_
              by_cases hl1 : l ∈ S₁ μ
              · simp only [hl1, ↓reduceIte]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
              · simp [hl1]
          _ ≤ ∑ μ ∈ Finset.univ.filter (fun μ : Fin m₁ => l ∈ S₁ μ),
                ∑ _u : Fin k₁, ∑ _v : Fin k₂, 4 * (4 * κ + 1) * |a μ| * d₂ :=
              Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun u _ =>
                Finset.sum_le_sum fun v _ => hsum_ν μ u v
          _ = 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * d₂ *
                ∑ μ ∈ Finset.univ.filter (fun μ : Fin m₁ => l ∈ S₁ μ), |a μ| := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun μ _ => by ring
          _ ≤ 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * d₂ * d₁ :=
              mul_le_mul_of_nonneg_left (hdeg₁ l hl) (by positivity)
          _ = 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * (d₁ * d₂) := by ring
      have hpart2 : (∑ μ : Fin m₁, ∑ ν : Fin m₂,
            if l ∈ S₂ ν then ∑ u : Fin k₁, ∑ v : Fin k₂,
              2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
            else 0) ≤ 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * (d₁ * d₂) := by
        rw [Finset.sum_comm]
        calc ∑ ν : Fin m₂, ∑ μ : Fin m₁,
              (if l ∈ S₂ ν then ∑ u : Fin k₁, ∑ v : Fin k₂,
                2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
              else 0)
            = ∑ ν ∈ Finset.univ.filter (fun ν : Fin m₂ => l ∈ S₂ ν),
                ∑ u : Fin k₁, ∑ v : Fin k₂, ∑ μ : Fin m₁,
                  2 * |a μ| * |b ν| *
                    Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun ν _ => ?_
              by_cases hl2 : l ∈ S₂ ν
              · simp only [hl2, ↓reduceIte]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
              · simp [hl2]
          _ ≤ ∑ ν ∈ Finset.univ.filter (fun ν : Fin m₂ => l ∈ S₂ ν),
                ∑ _u : Fin k₁, ∑ _v : Fin k₂, 4 * (4 * κ + 1) * |b ν| * d₁ :=
              Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun u _ =>
                Finset.sum_le_sum fun v _ => hsum_μ ν u v
          _ = 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * d₁ *
                ∑ ν ∈ Finset.univ.filter (fun ν : Fin m₂ => l ∈ S₂ ν), |b ν| := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => by ring
          _ ≤ 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * d₁ * d₂ :=
              mul_le_mul_of_nonneg_left (hdeg₂ l hl) (by positivity)
          _ = 4 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ) * (d₁ * d₂) := by ring
      calc (∑ μ : Fin m₁, ∑ ν : Fin m₂, ∑ u : Fin k₁, ∑ v : Fin k₂, ∑ ℓ : Fin 2, ∑ ord : Bool,
              if l ∈ S₁ μ ∪ S₂ ν then |coeff (μ, ν, u, v, ℓ, ord)| else 0)
          ≤ (∑ μ : Fin m₁, ∑ ν : Fin m₂,
              if l ∈ S₁ μ then ∑ u : Fin k₁, ∑ v : Fin k₂,
                2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
              else 0) +
            (∑ μ : Fin m₁, ∑ ν : Fin m₂,
              if l ∈ S₂ ν then ∑ u : Fin k₁, ∑ v : Fin k₂,
                2 * |a μ| * |b ν| * Real.exp (-(Nat.dist (cs₁ μ u) (cs₂ ν v) : ℝ) / (4 * κ))
              else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun μ _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun ν _ => hsplit_ind μ ν
        _ ≤ D * (d₁ * d₂) := by dsimp only [D]; linarith
  let g : ℝ := D ^ ((1 : ℝ) / ((k₁ + k₂ : ℕ) : ℝ))
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hD_pos _
  have hg_pow : g ^ (k₁ + k₂) = D := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    have hkne : (((k₁ + k₂ : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show k₁ + k₂ ≠ 0 by omega)
    rw [one_div_mul_cancel hkne, Real.rpow_one]
  have hres := hunscaled.rescale hg_pos
  have hcmul : g * c = c * g := mul_comm g c
  have hdiv : D * (d₁ * d₂) / g ^ (k₁ + k₂) = d₁ * d₂ := by
    rw [hg_pow, mul_div_cancel_left₀ _ hD_pos.ne']
  rwa [hcmul, hdiv] at hres

end ConcentratedStringsAndHamiltonians

end Papers.arxiv_2404_02966
