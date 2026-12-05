module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittoria Bonanzinga, Shalom Eliahou, "On
   the Gotzmann threshold of monomials", arXiv:2403.09497, https://arxiv.org/abs/2403.09497,
   DOI: https://doi.org/10.1007/s10801-025-01475-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.GotzmannMonomial

/-!
# Shared Definitions for Bonanzinga–Eliahou (Gotzmann Thresholds)

This module introduces the paper-specific definitions and basic simplification API for
V. Bonanzinga and S. Eliahou, *"On the Gotzmann threshold of monomials"* (`arXiv:2403.09497`),
on top of the canonical `MvPolynomial` Borel-ideal and Gotzmann-monomial carriers from
`PaperLib.RingTheory.BorelIdeal.GotzmannMonomial`.

Conventions:
- Monomials in `R_{n+2} = K[x_1, \dots, x_{n+2}]` are exponent vectors `u : Fin (n + 2) →₀ ℕ`,
  with `x_1 = X 0 > \dots > x_{n+2} = X (Fin.last (n + 1))` under `toLex`.
- Ambient tuples `(u₀ : Fin (n + 1) →₀ ℕ)` represent monomials in `S_{n+1}` embedded into
  `S_{n+2}` via `finsuppSnoc u₀ t` (`u₀ x_{n+2}^t`), so `n ≥ 1` corresponds to `n + 2 ≥ 3`.

## Main declarations

* `Papers.arxiv_2403_09497.truncExp`: variable truncation morphism `\pi_m : S_N → S_m`.
* `Papers.arxiv_2403_09497.target`: target monomial `\mg(u₀ x_{n+2}^t)`.
* `Papers.arxiv_2403_09497.iTarget`: `i`-truncated target `\pi_i(\mg(u₀ x_{n+2}^t))`.
* `Papers.arxiv_2403_09497.wTarget`: `(n+1)`-truncated target `w(t) = \pi(\mg(u₀ x_{n+2}^t))`.
* `Papers.arxiv_2403_09497.fFun`: last-variable exponent
  `f(t) = \deg_{x_{n+2}}(\mg(u₀ x_{n+2}^t))`.
* `Papers.arxiv_2403_09497.zCand`, `Papers.arxiv_2403_09497.zExists`,
  `Papers.arxiv_2403_09497.zMin`: minimal `z ≥_{lex} u₀ x_{n+2}^t` hitting `w(t)`.
* `Papers.arxiv_2403_09497.hFun`, `Papers.arxiv_2403_09497.kFun`: last-variable exponents
  `h(t)` and `k(t)` attached to `zMin`.

## Source correspondence

* `main.tex`:
  * Definition `\label{def target}` (`line 281`): `target`.
  * Truncation morphism `\pi_i` (`line 286`): `truncExp`.
  * Definition `\label{def i-target}` (`line 294`): `iTarget`, `wTarget`.
  * Notation `\label{nota w(t)}` (`line 445`, eq. `\eqref{eq w(t)}` `line 452`): `fFun`, `wTarget`.
  * Definition `\label{def z(t)}` (`line 607`): `zCand`, `zExists`, `zMin`.
  * Definition `\label{def h,k}` (`line 852`): `hFun`, `kFun`.

## Formalization Notes

None in this module (the `prop key` erratum at `main.tex:647` is formalized in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2403_09497

open Finset MvPolynomial PaperLib.MvPolynomial

private lemma degree_eq_sum_univ_defs {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

/-! ### 1. Variable truncation and `finsuppSnoc` / `prefixSum` bridges -/

/-- Variable truncation morphism `\pi_m : (Fin N →₀ ℕ) → (Fin m →₀ ℕ)` keeping the first `m`
variables (`m ≤ N`). -/
noncomputable def truncExp {m N : ℕ} (hm : m ≤ N) (u : Fin N →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ u (Fin.castLE hm i)

/-- Definitional expansion of `truncExp`. -/
theorem truncExp_def {m N : ℕ} (hm : m ≤ N) (u : Fin N →₀ ℕ) :
    truncExp hm u = Finsupp.equivFunOnFinite.symm fun i ↦ u (Fin.castLE hm i) := by
  rw [truncExp]

@[simp]
theorem truncExp_apply {m N : ℕ} (hm : m ≤ N) (u : Fin N →₀ ℕ) (i : Fin m) :
    truncExp hm u i = u (Fin.castLE hm i) := by
  rw [truncExp]; rfl

@[simp]
theorem truncExp_zero {m N : ℕ} (hm : m ≤ N) : truncExp hm (0 : Fin N →₀ ℕ) = 0 := by
  ext i; simp

@[simp]
theorem truncExp_add {m N : ℕ} (hm : m ≤ N) (u v : Fin N →₀ ℕ) :
    truncExp hm (u + v) = truncExp hm u + truncExp hm v := by
  ext i; simp

/-- `truncExp` commutes with finite sums of exponent tuples. -/
theorem truncExp_sum {ι : Type*} {m N : ℕ} (hm : m ≤ N) (s : Finset ι)
    (g : ι → Fin N →₀ ℕ) :
    truncExp hm (∑ i ∈ s, g i) = ∑ i ∈ s, truncExp hm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, truncExp_add, ih]

/-- `truncExp` commutes with natural-number scalar multiplication. -/
theorem truncExp_smul {m N : ℕ} (hm : m ≤ N) (c : ℕ) (u : Fin N →₀ ℕ) :
    truncExp hm (c • u) = c • truncExp hm u := by
  ext i; simp

@[simp]
theorem truncExp_single_of_lt {m N : ℕ} (hm : m ≤ N) {j : Fin N} (hj : j.val < m) (c : ℕ) :
    truncExp hm (Finsupp.single j c) = Finsupp.single ⟨j.val, hj⟩ c := by
  ext i
  simp only [truncExp_apply, Finsupp.single_apply]
  congr 1
  exact propext ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; exact this),
    fun h ↦ Fin.ext (by have := congrArg Fin.val h; exact this)⟩

@[simp]
theorem truncExp_single_of_le {m N : ℕ} (hm : m ≤ N) {j : Fin N} (hj : m ≤ j.val) (c : ℕ) :
    truncExp hm (Finsupp.single j c) = 0 := by
  ext i
  have hne : j ≠ Fin.castLE hm i := fun h ↦
    (Nat.lt_of_lt_of_le i.isLt hj).ne (congrArg Fin.val h).symm
  rw [truncExp_apply, Finsupp.single_eq_of_ne hne.symm, Finsupp.coe_zero, Pi.zero_apply]

@[simp]
theorem truncExp_refl {N : ℕ} (u : Fin N →₀ ℕ) : truncExp le_rfl u = u := by
  ext i; simp

@[simp]
theorem truncExp_init {N : ℕ} (u : Fin (N + 1) →₀ ℕ) :
    truncExp (Nat.le_succ N) u = finsuppInit u := by
  ext i; rw [truncExp_apply, finsuppInit_apply]; rfl

/-- Composing two truncations yields the truncation to the smaller prefix. -/
theorem truncExp_comp {m k N : ℕ} (hmk : m ≤ k) (hkN : k ≤ N) (u : Fin N →₀ ℕ) :
    truncExp hmk (truncExp hkN u) = truncExp (hmk.trans hkN) u := by
  ext i; simp

/-- Variable truncation commutes with `prefixSum`. -/
theorem truncExp_prefixSum {m N : ℕ} (hm : m ≤ N) (u : Fin N →₀ ℕ) :
    truncExp hm (prefixSum u) = prefixSum (truncExp hm u) := by
  ext k
  simp only [truncExp_apply, prefixSum_apply]
  refine (Finset.sum_bij (s := Finset.Iic k) (t := Finset.Iic (Fin.castLE hm k))
    (fun i _ ↦ Fin.castLE hm i)
    (fun i hi ↦ by
      have hi_le : i ≤ k := Finset.mem_Iic.mp hi
      exact Finset.mem_Iic.mpr (Fin.le_def.mpr (Fin.le_def.mp hi_le)))
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  have hj_le : j.val ≤ k.val := Fin.le_def.mp (Finset.mem_Iic.mp hj)
  exact ⟨⟨j.val, Nat.lt_of_le_of_lt hj_le k.isLt⟩,
    Finset.mem_Iic.mpr (Fin.le_def.mpr hj_le), Fin.ext rfl⟩

/-- Dropping the last variable commutes with `prefixSum`. -/
@[simp]
theorem finsuppInit_prefixSum {N : ℕ} (u : Fin (N + 1) →₀ ℕ) :
    finsuppInit (prefixSum u) = prefixSum (finsuppInit u) := by
  rw [← truncExp_init, truncExp_prefixSum, truncExp_init]

/-- Appending `t` to `u₀` before applying `prefixSum` gives `finsuppSnoc (prefixSum u₀)
(t + u₀.degree)`. -/
@[simp]
theorem prefixSum_finsuppSnoc {N : ℕ} (u₀ : Fin N →₀ ℕ) (t : ℕ) :
    prefixSum (finsuppSnoc u₀ t) = finsuppSnoc (prefixSum u₀) (t + u₀.degree) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [finsuppSnoc_last, show Fin.last N = ⟨(N + 1) - 1, Nat.sub_lt (Nat.succ_pos N)
      Nat.one_pos⟩ from rfl, prefixSum_last (Nat.succ_pos N)]
    have hdeg : (finsuppSnoc u₀ t).degree = t + u₀.degree := by
      simp [degree_eq_sum_univ_defs, Fin.sum_univ_castSucc, add_comm]
    exact hdeg
  · rw [finsuppSnoc_castSucc]
    have h := DFunLike.congr_fun (finsuppInit_prefixSum (finsuppSnoc u₀ t)) j
    rw [finsuppInit_apply, finsuppInit_snoc] at h
    exact h

/-- Splitting `finsuppSnoc u₀ t` as `finsuppSnoc u₀ 0 + Finsupp.single (Fin.last N) t`. -/
theorem finsuppSnoc_eq_add_single {N : ℕ} (u₀ : Fin N →₀ ℕ) (t : ℕ) :
    finsuppSnoc u₀ t = finsuppSnoc u₀ 0 + Finsupp.single (Fin.last N) t := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.castSucc_lt_last j |>.ne]

/-- Adding `Finsupp.single (Fin.last N) s` to `finsuppSnoc u₀ t` gives `finsuppSnoc u₀ (t + s)`. -/
@[simp]
theorem finsuppSnoc_add_single_last {N : ℕ} (u₀ : Fin N →₀ ℕ) (t s : ℕ) :
    finsuppSnoc u₀ t + Finsupp.single (Fin.last N) s = finsuppSnoc u₀ (t + s) := by
  rw [finsuppSnoc_eq_add_single u₀ t, add_assoc, ← Finsupp.single_add,
    ← finsuppSnoc_eq_add_single]

/-- `finsuppSnoc` respects addition of exponents and trailing powers. -/
theorem finsuppSnoc_add {N : ℕ} (u₀ v₀ : Fin N →₀ ℕ) (t s : ℕ) :
    finsuppSnoc (u₀ + v₀) (t + s) = finsuppSnoc u₀ t + finsuppSnoc v₀ s := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- `finsuppSnoc 0 0 = 0`. -/
@[simp]
theorem finsuppSnoc_zero (N : ℕ) : finsuppSnoc (0 : Fin N →₀ ℕ) 0 = 0 := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Adding `t` on the right via `finsuppSnoc` preserves and reflects non-strict `toLex`. -/
theorem toLex_finsuppSnoc_le_iff {N : ℕ} (u₀ v₀ : Fin N →₀ ℕ) (t : ℕ) :
    toLex (finsuppSnoc u₀ t) ≤ toLex (finsuppSnoc v₀ t) ↔ toLex u₀ ≤ toLex v₀ := by
  simp only [le_iff_eq_or_lt, toLex_snoc_lt_iff]
  constructor
  · rintro (h | h)
    · left; exact congrArg toLex (finsuppSnoc_injective t (ofLex.injective h))
    · exact Or.inr h
  · rintro (h | h)
    · left; rw [ofLex.injective h]
    · exact Or.inr h

/-! ### 2. Targets `target`, `iTarget`, `wTarget`, and `fFun` -/

/-- The target monomial `target u₀ t = mgMonomial (finsuppSnoc u₀ t)` (`u₀ x_{n+2}^t`). -/
noncomputable def target {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) : Fin (n + 2) →₀ ℕ :=
  mgMonomial (finsuppSnoc u₀ t)

/-- Definitional expansion of `target`. -/
theorem target_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    target u₀ t = mgMonomial (finsuppSnoc u₀ t) := by rw [target]

/-- `target u₀ t` equals the `t`-th iterate of `prefixSum` on `target u₀ 0`. -/
theorem target_eq_iterate {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    target u₀ t = prefixSum^[t] (target u₀ 0) := by
  rw [target_def, target_def, finsuppSnoc_eq_add_single, mgMonomial_add_single_last_iterate]

/-- The `i`-truncated target `\pi_i(\mg(u₀ x_{n+2}^t))`. -/
noncomputable def iTarget {n i : ℕ} (hi : i ≤ n + 2) (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    Fin i →₀ ℕ :=
  truncExp hi (target u₀ t)

/-- Definitional expansion of `iTarget`. -/
theorem iTarget_def {n i : ℕ} (hi : i ≤ n + 2) (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    iTarget hi u₀ t = truncExp hi (target u₀ t) := by rw [iTarget]

/-- The `(n+1)`-target `w(t) = \pi_{n+1}(\mg(u₀ x_{n+2}^t))` in `n + 1` variables. -/
noncomputable def wTarget {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) : Fin (n + 1) →₀ ℕ :=
  finsuppInit (target u₀ t)

/-- Definitional expansion of `wTarget`. -/
theorem wTarget_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    wTarget u₀ t = finsuppInit (target u₀ t) := by rw [wTarget]

/-- `wTarget u₀ t` coincides with `iTarget` at `i = n + 1`. -/
theorem wTarget_eq_iTarget {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    wTarget u₀ t = iTarget (Nat.le_succ (n + 1)) u₀ t := by
  rw [wTarget_def, iTarget_def, truncExp_init]

/-- The last-variable exponent `f(t) = \deg_{x_{n+2}}(\mg(u₀ x_{n+2}^t))`. -/
noncomputable def fFun {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) : ℕ :=
  target u₀ t (Fin.last (n + 1))

/-- Definitional expansion of `fFun`. -/
theorem fFun_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    fFun u₀ t = target u₀ t (Fin.last (n + 1)) := by rw [fFun]

/-- Decomposition `\mg(u₀ x_{n+2}^t) = w(t) x_{n+2}^{f(t)}`. -/
theorem target_eq_snoc_wTarget_fFun {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    target u₀ t = finsuppSnoc (wTarget u₀ t) (fFun u₀ t) := by
  rw [wTarget_def, fFun_def, finsuppSnoc_init_last]

/-! ### 3. Minimal hitting monomial `z_n(t)` and exponents `h(t)`, `k(t)` -/

/-- Candidate monomials `z ≥_{lex} u₀ x_{n+2}^t` of equal total degree whose truncated path cost
`finsuppInit (lexCost (u₀ x_{n+2}^t) z)` equals `wTarget u₀ t`. -/
noncomputable def zCand {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    Finset (Fin (n + 2) →₀ ℕ) :=
  {z ∈ lexUpperSeg (finsuppSnoc u₀ t) |
    finsuppInit (lexCost (finsuppSnoc u₀ t) z) = wTarget u₀ t}

/-- Definitional expansion of `zCand`. -/
theorem zCand_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    zCand u₀ t =
      {z ∈ lexUpperSeg (finsuppSnoc u₀ t) |
        finsuppInit (lexCost (finsuppSnoc u₀ t) z) = wTarget u₀ t} := by
  rw [zCand]

@[simp]
theorem mem_zCand {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} {z : Fin (n + 2) →₀ ℕ} :
    z ∈ zCand u₀ t ↔
      z.degree = (finsuppSnoc u₀ t).degree ∧
      toLex (finsuppSnoc u₀ t) ≤ toLex z ∧
      finsuppInit (lexCost (finsuppSnoc u₀ t) z) = wTarget u₀ t := by
  simp only [zCand_def, Finset.mem_filter, mem_lexUpperSeg, and_assoc]

/-- Existence predicate for `z_n(t)`: there exists `z ≥_{lex} u₀ x_{n+2}^t` of the same degree
with `finsuppInit (lexCost (u₀ x_{n+2}^t) z) = wTarget u₀ t`. -/
def zExists {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) : Prop :=
  (zCand u₀ t).Nonempty

/-- Definitional expansion of `zExists`. -/
theorem zExists_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    zExists u₀ t = (zCand u₀ t).Nonempty := by rw [zExists]

/-- Characterization of `zExists`. -/
theorem zExists_iff {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} :
    zExists u₀ t ↔
      ∃ z : Fin (n + 2) →₀ ℕ,
        z.degree = (finsuppSnoc u₀ t).degree ∧
        toLex (finsuppSnoc u₀ t) ≤ toLex z ∧
        finsuppInit (lexCost (finsuppSnoc u₀ t) z) = wTarget u₀ t := by
  simp only [zExists_def, Finset.Nonempty, mem_zCand]

/-- The lexicographically smallest monomial `z_n(t)` in `zCand u₀ t` when `zExists u₀ t` holds
(defaulting to `finsuppSnoc u₀ t` when `¬ zExists u₀ t`). -/
noncomputable def zMin {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) : Fin (n + 2) →₀ ℕ := by
  classical
  exact if h : zExists u₀ t then
    ofLex (((zCand u₀ t).image toLex).min' (Finset.image_nonempty.mpr (zExists_def u₀ t ▸ h)))
  else finsuppSnoc u₀ t

/-- Characterization of `zMin u₀ t` when `zExists u₀ t` holds. -/
theorem zMin_eq_of_exists {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : zExists u₀ t) :
    zMin u₀ t =
      ofLex (((zCand u₀ t).image toLex).min'
        (Finset.image_nonempty.mpr (zExists_def u₀ t ▸ h))) := by
  rw [zMin, dite_eq_left h]

/-- Characterization of `zMin u₀ t` when `¬ zExists u₀ t`. -/
theorem zMin_eq_of_not_exists {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : ¬ zExists u₀ t) :
    zMin u₀ t = finsuppSnoc u₀ t := by
  rw [zMin, dite_eq_right h]

/-- When `zExists u₀ t` holds, `zMin u₀ t ∈ zCand u₀ t`. -/
theorem zMin_mem {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : zExists u₀ t) :
    zMin u₀ t ∈ zCand u₀ t := by
  rw [zMin_eq_of_exists h]
  have hmem := Finset.min'_mem ((zCand u₀ t).image toLex)
    (Finset.image_nonempty.mpr (zExists_def u₀ t ▸ h))
  rcases Finset.mem_image.mp hmem with ⟨z, hz, hz_eq⟩
  rwa [← hz_eq]

/-- When `zExists u₀ t` holds, `zMin u₀ t` has the same degree as `finsuppSnoc u₀ t`. -/
theorem zMin_degree {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : zExists u₀ t) :
    (zMin u₀ t).degree = (finsuppSnoc u₀ t).degree :=
  (mem_zCand.mp (zMin_mem h)).1

/-- When `zExists u₀ t` holds, `toLex (finsuppSnoc u₀ t) ≤ toLex (zMin u₀ t)`. -/
theorem toLex_le_zMin {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : zExists u₀ t) :
    toLex (finsuppSnoc u₀ t) ≤ toLex (zMin u₀ t) :=
  (mem_zCand.mp (zMin_mem h)).2.1

/-- When `zExists u₀ t` holds, `finsuppInit (lexCost (finsuppSnoc u₀ t) (zMin u₀ t)) = wTarget
u₀ t`. -/
theorem finsuppInit_lexCost_zMin {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : zExists u₀ t) :
    finsuppInit (lexCost (finsuppSnoc u₀ t) (zMin u₀ t)) = wTarget u₀ t :=
  (mem_zCand.mp (zMin_mem h)).2.2

/-- `zMin u₀ t` is lexicographically `≤` every element of `zCand u₀ t`. -/
theorem zMin_le_of_mem_zCand {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} {z : Fin (n + 2) →₀ ℕ}
    (hz : z ∈ zCand u₀ t) :
    toLex (zMin u₀ t) ≤ toLex z := by
  have hex : zExists u₀ t := zExists_def u₀ t |>.mpr ⟨z, hz⟩
  rw [zMin_eq_of_exists hex]
  simpa using Finset.min'_le ((zCand u₀ t).image toLex) (toLex z)
    (Finset.mem_image_of_mem toLex hz)

/-- Uniqueness characterization of `zMin u₀ t`: any minimum element of `zCand u₀ t` equals
`zMin u₀ t`. -/
theorem eq_zMin_of_mem_of_le {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} {z : Fin (n + 2) →₀ ℕ}
    (hz : z ∈ zCand u₀ t) (hmin : ∀ w ∈ zCand u₀ t, toLex z ≤ toLex w) :
    z = zMin u₀ t := by
  have hex : zExists u₀ t := zExists_def u₀ t |>.mpr ⟨z, hz⟩
  have hle : toLex z = toLex (zMin u₀ t) :=
    le_antisymm (hmin (zMin u₀ t) (zMin_mem hex)) (zMin_le_of_mem_zCand hz)
  exact ofLex.injective hle

/-- The last-variable exponent `h(t) = \deg_{x_{n+2}}(\mu_{n+2}(u₀ x_{n+2}^t, z_n(t)))`
(well-defined whenever `zExists u₀ t`). -/
noncomputable def hFun {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) : ℕ :=
  lexCost (finsuppSnoc u₀ t) (zMin u₀ t) (Fin.last (n + 1))

/-- Definitional expansion of `hFun`. -/
theorem hFun_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    hFun u₀ t = lexCost (finsuppSnoc u₀ t) (zMin u₀ t) (Fin.last (n + 1)) := by
  rw [hFun]

/-- When `zExists u₀ t` holds, `lexCost (finsuppSnoc u₀ t) (zMin u₀ t)` decomposes as
`finsuppSnoc (wTarget u₀ t) (hFun u₀ t)`. -/
theorem lexCost_zMin_eq_snoc {n : ℕ} {u₀ : Fin (n + 1) →₀ ℕ} {t : ℕ} (h : zExists u₀ t) :
    lexCost (finsuppSnoc u₀ t) (zMin u₀ t) = finsuppSnoc (wTarget u₀ t) (hFun u₀ t) := by
  rw [← finsuppSnoc_init_last (lexCost (finsuppSnoc u₀ t) (zMin u₀ t)),
    finsuppInit_lexCost_zMin h, hFun_def]

/-- The last-variable exponent `k(t) = \deg_{x_{n+2}}(z_n(t))` (well-defined whenever
`zExists u₀ t`). -/
noncomputable def kFun {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) : ℕ :=
  zMin u₀ t (Fin.last (n + 1))

/-- Definitional expansion of `kFun`. -/
theorem kFun_def {n : ℕ} (u₀ : Fin (n + 1) →₀ ℕ) (t : ℕ) :
    kFun u₀ t = zMin u₀ t (Fin.last (n + 1)) := by
  rw [kFun]

end Papers.arxiv_2403_09497
