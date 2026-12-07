module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v2), https://arxiv.org/abs/2408.02785v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.ThompsonInfinitePresentation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Algebraic Aspects of Homotopy Idempotents and Endomorphisms of Free Groups

This module formalizes Section 3 ("Algebraic aspects of idempotents", `main.tex` lines 236–338)
and the free-group conjugation lemma in Section 5 (`main.tex` lines 447–478) of Jerzy Dydak,
*Splitting of homotopy idempotents revisited*, `arXiv:2408.02785v2`, over the canonical carriers
`ThompsonGroupFReal` and `ThompsonGroupF.ThompsonFInfinitePresented` from `PaperLib` and
`FreeGroup` / `IsFreeGroup` from `Mathlib`. All declarations in this module are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2408_02785.thompsonShift_iterate_gamma`,
  `Papers.arxiv_2408_02785.thompsonShift_conj_zero`: shift iteration on the infinite generator
  sequence $\gamma_n$ of `ThompsonGroupFReal` and conjugation relation
  $s^2(u) = \gamma_0^{-1} s(u) \gamma_0$.
- `Papers.arxiv_2408_02785.freeAbelianSubgroupsOfF`,
  `Papers.arxiv_2408_02785.thompsonFreeAbelianFinHom`,
  `Papers.arxiv_2408_02785.thompsonFreeAbelianFinHom_injective`: pairwise commutativity and
  $\mathbb{Z}$-linear independence of the elements $a_{3i}^{-1} a_{3i+1}$ in Thompson's group $F$,
  together with the canonical finite-rank monomorphism
  $\mathrm{Multiplicative}(\mathrm{Fin}\, m \to \mathbb{Z}) \hookrightarrow F$.
- `Papers.arxiv_2408_02785.l4HellerFreyd`, `Papers.arxiv_2408_02785.l4HellerFreyd_presented`:
  Freyd–Heller conjugacy reduction of nontrivial elements of $F$ to $a_i^n s^{i+1}(b)$ with
  $i \in \{0, 1\}$ and $n \ne 0$.
- `Papers.arxiv_2408_02785.conjEndomorphism`, `Papers.arxiv_2408_02785.l2HellerFreyd`:
  conjugation of an endomorphism $f : G \to* G$ satisfying $f^2(x) = x_0^{-1} f(x) x_0$ and
  $x_0 = f(y)$ to a strict idempotent endomorphism $g(x) = y f(x) y^{-1}$.
- `Papers.arxiv_2408_02785.generalConjugation`,
  `Papers.arxiv_2408_02785.generalConjugation_printed_exponent_counterexample`: repaired
  iterated conjugation identity $x_i^{-1} f^m(x) x_i = f^{m+1}(x)$ for $i < m$, paired with a
  counterexample on `(ThompsonGroupFReal, shift, gamma 0)` refuting the printed exponent
  $m + i + 1$.
- `Papers.arxiv_2408_02785.thompsonPresentedEndomorphismHom`,
  `Papers.arxiv_2408_02785.thompsonEndomorphismHom`: canonical homomorphism $e : F \to* G$
  sending $a_k \mapsto f^k(x_0)$ and intertwining the shift endomorphism with $f$.
- `Papers.arxiv_2408_02785.superConjugation`, `Papers.arxiv_2408_02785.superConjugation_nat`,
  `Papers.arxiv_2408_02785.superConjugation_printed_exponent_counterexample`: repaired power
  conjugation identity $x_i^{-k} f^m(x) x_i^k = f^{m+k}(x)$ for $i < m$, paired with a
  counterexample refuting the printed exponent $m + (i + 1) k$.
- `Papers.arxiv_2408_02785.basicIdempotentResult`,
  `Papers.arxiv_2408_02785.t1HellerFreyd`: when $x_i^k \in \mathrm{im}(f^{i+1})$ for some
  $k \ge 1$, or when the canonical homomorphism $e : F \to* G$ is not injective, a positive
  power $f^n$ ($n \ge 1$) is conjugate to an idempotent endomorphism $g : G \to* G$.
- `Papers.arxiv_2408_02785.freeGroupEndomorphism_conjugate_id_of_fin`,
  `Papers.arxiv_2408_02785.freeGroupEndomorphism_conjugate_id`: an endomorphism of a free
  group whose precomposition with every homomorphism from a finitely generated free group is
  conjugate to that homomorphism is globally inner (conjugate to $\mathrm{id}_G$).

## Source correspondence

- Section 3 (`main.tex` lines 236–338):
  - Thompson group $F$, generators $a_i$, shift $s$: `main.tex` lines 239–240.
  - Lemma 3.1 (`\label{FreeAbelianSubgroupsOfF}`, `main.tex` lines 245–247):
    `freeAbelianSubgroupsOfF`, `thompsonFreeAbelianFinHom`,
    `thompsonFreeAbelianFinHom_injective`.
  - Canonical homomorphism $e : F \to G$ (`main.tex` lines 249–251):
    `thompsonEndomorphismHom`, `thompsonPresentedEndomorphismHom`.
  - Lemma 3.2 (`\label{L4Heller-Freyd}`, `main.tex` lines 254–257):
    `l4HellerFreyd`, `l4HellerFreyd_presented`.
  - Lemma 3.3 (`\label{L2Heller-Freyd}`, `main.tex` lines 259–271):
    `conjEndomorphism`, `l2HellerFreyd`.
  - Lemma 3.4 (`\label{GeneralConjugation}`, `main.tex` lines 273–290):
    `generalConjugation`, `generalConjugation_printed_exponent_counterexample`.
  - Corollary 3.5 (`\label{SuperConjugation}`, `main.tex` lines 292–303):
    `superConjugation`, `superConjugation_nat`,
    `superConjugation_printed_exponent_counterexample`.
  - Corollary 3.6 (`\label{BasicIdempotentResult}`, `main.tex` lines 305–320):
    `basicIdempotentResult`.
  - Lemma 3.7 (`\label{T1Heller-Freyd}`, `main.tex` lines 324–334):
    `t1HellerFreyd`.
- Section 5 (`main.tex` lines 447–478):
  - Lemma 5.5 (`main.tex` lines 447–478):
    `freeGroupEndomorphism_conjugate_id_of_fin`, `freeGroupEndomorphism_conjugate_id`.

## Formalization Notes

- In Lemma 3.4 (`\label{GeneralConjugation}`, `main.tex` lines 277–289) of `arXiv:2408.02785v2`,
  the right-hand exponent is printed as $f^{m+i+1}(x)$ instead of $f^{m+1}(x)$. In the inductive
  step (applying $f$ to $x_i^{-1} f^{m-1}(x) x_i = f^m(x)$ for $i < m - 1$), both the left-hand
  and right-hand iterate counts increase by $1$, keeping their difference equal to $1$ rather
  than $i + 1$ (consistent with the Thompson relation $a_i^{-1} a_j a_i = a_{j+1}$ used later in
  Section 5, `main.tex` line 412). Similarly, iterating conjugation $k$ times in Corollary 3.5
  (`\label{SuperConjugation}`, `main.tex` line 297) yields $f^{m+k}(x)$ rather than
  $f^{m+(i+1)k}(x)$. The declarations `generalConjugation_printed_exponent_counterexample` and
  `superConjugation_printed_exponent_counterexample` verify on the canonical shift model
  `(ThompsonGroupFReal, shift, gamma 0)` at $i = 1, m = 2, k = 1, x = \gamma_0$ that the printed
  exponents do not hold ($\gamma_3 \ne \gamma_4$). Corollary 3.6
  and Lemma 3.7 remain valid verbatim with $n = k (i + 1)$ by applying
  the repaired Corollary 3.5 to the $n$-th power $x_i^n = (x_i^k)^{i+1} \in \mathrm{im}(f^n)$.
-/

public section

namespace Papers.arxiv_2408_02785

open ThompsonGroupF

/-! ### 1. Shift iteration and free abelian subgroups of Thompson's group $F$ (Lemma 3.1) -/

/-- Iterating `ThompsonGroupFReal.shift` $k$ times shifts the $n$-th generator $\gamma_n$ to
$\gamma_{n + k}$. -/
@[simp, grind =] theorem thompsonShift_iterate_gamma (k n : ℕ) :
    (ThompsonGroupFReal.shift^[k]) (ThompsonGroupFReal.gamma n) =
      ThompsonGroupFReal.gamma (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ThompsonGroupFReal.shift_gamma, ih]
    ring_nf

/-- Extensionality for group homomorphisms out of `ThompsonGroupFReal` via its infinite
generator sequence `ThompsonGroupFReal.gamma`. -/
theorem thompsonGroupFReal_hom_ext {G : Type*} [Group G]
    {φ ψ : ThompsonGroupFReal →* G}
    (h : ∀ n : ℕ, φ (ThompsonGroupFReal.gamma n) = ψ (ThompsonGroupFReal.gamma n)) :
    φ = ψ := by
  have heq : φ.comp thompsonFInfinitePresentedMulEquivReal.toMonoidHom =
      ψ.comp thompsonFInfinitePresentedMulEquivReal.toMonoidHom := by
    ext n
    simpa using h n
  ext x
  obtain ⟨w, rfl⟩ := thompsonFInfinitePresentedMulEquivReal.surjective x
  exact DFunLike.congr_fun heq w

/-- The square of `ThompsonGroupFReal.shift` equals conjugation of `ThompsonGroupFReal.shift`
by `ThompsonGroupFReal.gamma 0`. -/
theorem thompsonShift_conj_zero (u : ThompsonGroupFReal) :
    ThompsonGroupFReal.shift (ThompsonGroupFReal.shift u) =
      (ThompsonGroupFReal.gamma 0)⁻¹ * ThompsonGroupFReal.shift u *
        ThompsonGroupFReal.gamma 0 := by
  obtain ⟨w, rfl⟩ := thompsonFInfinitePresentedMulEquivReal.surjective u
  rw [← thompsonFInfinitePresentedMulEquivReal_shift,
    ← thompsonFInfinitePresentedMulEquivReal_shift,
    ← ThompsonFInfinitePresented.conj_shift, map_mul, map_mul, map_inv,
    thompsonFInfinitePresentedMulEquivReal_of]

private noncomputable def finToFinsuppAddHom (m : ℕ) : (Fin m → ℤ) →+ (ℕ →₀ ℤ) where
  toFun v := ∑ j : Fin m, Finsupp.single j.1 (v j)
  map_zero' := by simp
  map_add' v w := by simp [Finsupp.single_add, Finset.sum_add_distrib]

private theorem finToFinsuppAddHom_apply_coe (m : ℕ) (v : Fin m → ℤ) (j : Fin m) :
    finToFinsuppAddHom m v j.1 = v j := by
  change (Finsupp.lapply (R := ℤ) j.1) (∑ i : Fin m, Finsupp.single i.1 (v i)) = v j
  rw [map_sum]
  simp [Finsupp.single_apply, Fin.val_inj]

private theorem finToFinsuppAddHom_injective (m : ℕ) :
    Function.Injective (finToFinsuppAddHom m) := by
  intro v w h
  ext j
  have hj := DFunLike.congr_fun h j.1
  rwa [finToFinsuppAddHom_apply_coe, finToFinsuppAddHom_apply_coe] at hj

/-- Canonical group homomorphism from the rank-$m$ free abelian group
`Multiplicative (Fin m → ℤ)` into `ThompsonGroupFReal`, sending a tuple $v$ to the ordered
product of $e_j^{v_j}$ over $j : \mathrm{Fin}\, m$, where
$e_j = \gamma_{3j}^{-1} \gamma_{3j+1}$. -/
noncomputable def thompsonFreeAbelianFinHom (m : ℕ) :
    Multiplicative (Fin m → ℤ) →* ThompsonGroupFReal :=
  ThompsonGroupFReal.finsuppLift.comp (AddMonoidHom.toMultiplicative (finToFinsuppAddHom m))

@[simp, grind =] theorem thompsonFreeAbelianFinHom_apply (m : ℕ)
    (v : Multiplicative (Fin m → ℤ)) :
    thompsonFreeAbelianFinHom m v =
      (((∏ j : Fin m,
          (⟨ThompsonGroupFReal.freeAbelianGen j.1,
              ThompsonGroupFReal.freeAbelianGen_mem_freeAbelianSubgroup j.1⟩ :
            ThompsonGroupFReal.freeAbelianSubgroup) ^ v.toAdd j) :
          ThompsonGroupFReal.freeAbelianSubgroup) : ThompsonGroupFReal) := by
  rw [thompsonFreeAbelianFinHom, MonoidHom.comp_apply, ThompsonGroupFReal.finsuppLift_def]
  congr 1
  change ThompsonGroupFReal.freeAbelianSubgroupHom
      (Multiplicative.ofAdd (∑ j : Fin m, Finsupp.single j.1 (v.toAdd j))) = _
  have hprod :
      (Multiplicative.ofAdd (∑ j : Fin m, Finsupp.single j.1 (v.toAdd j)) :
          Multiplicative (ℕ →₀ ℤ)) =
        ∏ j : Fin m, Multiplicative.ofAdd (Finsupp.single j.1 (v.toAdd j)) := by
    simp [ofAdd_sum]
  rw [hprod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  apply Subtype.ext
  simpa [ThompsonGroupFReal.finsuppLift_def] using
    ThompsonGroupFReal.finsuppLift_single j.1 (v.toAdd j)

theorem thompsonFreeAbelianFinHom_apply_listProd (m : ℕ)
    (v : Multiplicative (Fin m → ℤ)) :
    thompsonFreeAbelianFinHom m v =
      ((List.finRange m).map fun j ↦
        ThompsonGroupFReal.freeAbelianGen j.1 ^ v.toAdd j).prod := by
  rw [thompsonFreeAbelianFinHom_apply]
  rw [show (Finset.univ : Finset (Fin m)) = (List.finRange m).toFinset by
    ext j; simp]
  rw [List.prod_toFinset _ (List.nodup_finRange m)]
  change ThompsonGroupFReal.freeAbelianSubgroup.subtype _ = _
  rw [map_list_prod, List.map_map]
  rfl

theorem thompsonFreeAbelianFinHom_def (m : ℕ) :
    ⇑(thompsonFreeAbelianFinHom m) = fun v : Multiplicative (Fin m → ℤ) ↦
      ((List.finRange m).map fun j ↦
        ThompsonGroupFReal.freeAbelianGen j.1 ^ v.toAdd j).prod :=
  funext (thompsonFreeAbelianFinHom_apply_listProd m)

theorem thompsonFreeAbelianFinHom_single (m : ℕ) (j : Fin m) (n : ℤ) :
    thompsonFreeAbelianFinHom m (Multiplicative.ofAdd (Pi.single j n)) =
      ThompsonGroupFReal.freeAbelianGen j.1 ^ n := by
  rw [thompsonFreeAbelianFinHom_apply,
    Finset.prod_eq_single j
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- For every rank $m \in \mathbb{N}$, the homomorphism `thompsonFreeAbelianFinHom m` embeds
`Multiplicative (Fin m → ℤ)` injectively into `ThompsonGroupFReal`. -/
theorem thompsonFreeAbelianFinHom_injective (m : ℕ) :
    Function.Injective (thompsonFreeAbelianFinHom m) := by
  rw [thompsonFreeAbelianFinHom]
  refine ThompsonGroupFReal.finsuppLift_injective.comp fun a b hab ↦ ?_
  exact congrArg Multiplicative.ofAdd
    (finToFinsuppAddHom_injective m (congrArg Multiplicative.toAdd hab))

/-- The elements $e_i = \gamma_{3i}^{-1} \gamma_{3i+1}$ ($i \in \mathbb{N}$) of Thompson's
group `ThompsonGroupFReal` commute pairwise and are $\mathbb{Z}$-linearly independent. -/
theorem freeAbelianSubgroupsOfF :
    (∀ i j : ℕ,
      Commute (ThompsonGroupFReal.freeAbelianGen i) (ThompsonGroupFReal.freeAbelianGen j)) ∧
    Function.Injective ThompsonGroupFReal.finsuppLift ∧
    Function.Injective ThompsonGroupFReal.freeAbelianLift :=
  ⟨ThompsonGroupFReal.commute_freeAbelianGen,
    ThompsonGroupFReal.finsuppLift_injective,
    ThompsonGroupFReal.freeAbelianLift_injective⟩

/-! ### 2. Freyd–Heller conjugacy reduction and strict idempotency (Lemmas 3.2 and 3.3) -/

/-- Every nontrivial element $u \ne 1$ of `ThompsonGroupFReal` is conjugate to
$\gamma_i^n \cdot s^{i+1}(b)$ for some $i \in \{0, 1\}$, $n \in \mathbb{Z}$ with $n \ne 0$,
and $b \in F$. -/
theorem l4HellerFreyd {u : ThompsonGroupFReal} (hu : u ≠ 1) :
    ∃ (i : ℕ) (n : ℤ) (b : ThompsonGroupFReal),
      (i = 0 ∨ i = 1) ∧ n ≠ 0 ∧
        IsConj u (ThompsonGroupFReal.gamma i ^ n *
          (ThompsonGroupFReal.shift^[i + 1]) b) := by
  obtain ⟨i, n, b, hn, hconj⟩ := ThompsonGroupFReal.freydHeller_L4_symm hu
  exact ⟨i.1, n, b, by omega, hn, hconj⟩

/-- Presentation-carrier version of Freyd–Heller conjugacy reduction on
`ThompsonFInfinitePresented`. -/
theorem l4HellerFreyd_presented {u : ThompsonFInfinitePresented} (hu : u ≠ 1) :
    ∃ (i : ℕ) (n : ℤ) (b : ThompsonFInfinitePresented),
      (i = 0 ∨ i = 1) ∧ n ≠ 0 ∧
        IsConj u (ThompsonFInfinitePresented.of i ^ n *
          (ThompsonFInfinitePresented.shift^[i + 1]) b) := by
  obtain ⟨i, n, b, hn, hconj⟩ := ThompsonFInfinitePresented.freydHeller_L4_symm hu
  exact ⟨i.1, n, b, by omega, hn, hconj⟩

/-- Inner conjugate $(x \mapsto y \cdot f(x) \cdot y^{-1})$ of a group endomorphism
$f : G \to* G$ by $y \in G$. -/
def conjEndomorphism {G : Type*} [Group G] (f : G →* G) (y : G) : G →* G :=
  (MulAut.conj y).toMonoidHom.comp f

theorem conjEndomorphism_def {G : Type*} [Group G] (f : G →* G) (y : G) :
    conjEndomorphism f y = (MulAut.conj y).toMonoidHom.comp f := by
  rfl

@[simp, grind =] theorem conjEndomorphism_apply {G : Type*} [Group G]
    (f : G →* G) (y x : G) :
    conjEndomorphism f y x = y * f x * y⁻¹ := by
  rfl

/-- If $f : G \to* G$ satisfies $f(f(x)) = x_0^{-1} f(x) x_0$ for all $x \in G$ and
$x_0 = f(y)$, then `conjEndomorphism f y` is a strict idempotent endomorphism. -/
theorem conjEndomorphism_comp_self {G : Type*} [Group G] (f : G →* G) (x₀ y : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) (hy : x₀ = f y) :
    (conjEndomorphism f y).comp (conjEndomorphism f y) = conjEndomorphism f y := by
  ext x
  simp only [MonoidHom.comp_apply, conjEndomorphism_apply, map_mul, map_inv, hf x, hy]
  group

/-- If an endomorphism $f : G \to* G$ satisfies $f(f(x)) = x_0^{-1} f(x) x_0$ for all $x \in G$
and $x_0 = f(y)$ for some $y \in G$, then $f$ is conjugate via $y$ to an idempotent group
endomorphism $g : G \to* G$ satisfying $g \circ g = g$. -/
theorem l2HellerFreyd {G : Type*} [Group G] (f : G →* G) (x₀ y : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) (hy : x₀ = f y) :
    ∃ g : G →* G, (∀ x : G, g x = y * f x * y⁻¹) ∧ g.comp g = g :=
  ⟨conjEndomorphism f y, fun x ↦ conjEndomorphism_apply f y x,
    conjEndomorphism_comp_self f x₀ y hf hy⟩

/-! ### 3. Iterated conjugation, counterexamples, and Thompson homomorphism
(Lemma 3.4, Corollary 3.5, and `main.tex:249-251`) -/

/-- Repaired iterated conjugation formula: if $f : G \to* G$ satisfies
$f(f(x)) = x_0^{-1} f(x) x_0$ for all $x \in G$, then for $x_i = f^i(x_0)$ and every $i < m$,
$x_i^{-1} f^m(x) x_i = f^{m+1}(x)$. -/
theorem generalConjugation {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) {i m : ℕ} (him : i < m) (x : G) :
    ((f^[i]) x₀)⁻¹ * (f^[m]) x * (f^[i]) x₀ = (f^[m + 1]) x := by
  induction i generalizing m with
  | zero =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt him)
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply']
    exact (hf ((f^[m']) x)).symm
  | succ i ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt him))
    have him' : i < m' := Nat.lt_of_succ_lt_succ him
    have hstep := congrArg f (ih him')
    simpa only [Function.iterate_succ_apply', map_mul, map_inv] using hstep

/-- Counterexample on `(ThompsonGroupFReal, shift, gamma 0)` showing that the printed
right-hand exponent $m + i + 1$ fails at $i = 1 < 2 = m$ and $x = \gamma_0$. -/
theorem generalConjugation_printed_exponent_counterexample :
    (∀ u : ThompsonGroupFReal,
      ThompsonGroupFReal.shift (ThompsonGroupFReal.shift u) =
        (ThompsonGroupFReal.gamma 0)⁻¹ * ThompsonGroupFReal.shift u *
          ThompsonGroupFReal.gamma 0) ∧
    (1 : ℕ) < 2 ∧
    ((ThompsonGroupFReal.shift^[1]) (ThompsonGroupFReal.gamma 0))⁻¹ *
        (ThompsonGroupFReal.shift^[2]) (ThompsonGroupFReal.gamma 0) *
        (ThompsonGroupFReal.shift^[1]) (ThompsonGroupFReal.gamma 0) ≠
      (ThompsonGroupFReal.shift^[2 + 1 + 1]) (ThompsonGroupFReal.gamma 0) := by
  refine ⟨thompsonShift_conj_zero, by omega, ?_⟩
  rw [generalConjugation ThompsonGroupFReal.shift (ThompsonGroupFReal.gamma 0)
    thompsonShift_conj_zero (by omega : 1 < 2)]
  simp only [thompsonShift_iterate_gamma, zero_add]
  intro heq
  have h1 : ThompsonGroupFReal.freeAbelianGen 1 = 1 := by
    rw [ThompsonGroupFReal.freeAbelianGen_def]
    simp [heq]
  exact ThompsonGroupFReal.freeAbelianGen_ne_one 1 h1

/-- Canonical homomorphism from `ThompsonFInfinitePresented` to $G$ associated to an
endomorphism $f : G \to* G$ satisfying $f(f(x)) = x_0^{-1} f(x) x_0$, mapping the $k$-th
generator to $f^k(x_0)$. -/
def thompsonPresentedEndomorphismHom {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    ThompsonFInfinitePresented →* G :=
  ThompsonFInfinitePresented.toGroup (fun k ↦ (f^[k]) x₀)
    (fun hij ↦ generalConjugation f x₀ hf hij x₀)

theorem thompsonPresentedEndomorphismHom_def {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    thompsonPresentedEndomorphismHom f x₀ hf =
      ThompsonFInfinitePresented.toGroup (fun k ↦ (f^[k]) x₀)
        (fun hij ↦ generalConjugation f x₀ hf hij x₀) := by
  rfl

@[simp, grind =] theorem thompsonPresentedEndomorphismHom_of {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) (k : ℕ) :
    thompsonPresentedEndomorphismHom f x₀ hf (ThompsonFInfinitePresented.of k) =
      (f^[k]) x₀ :=
  ThompsonFInfinitePresented.toGroup_of _ _ k

theorem thompsonPresentedEndomorphismHom_shift {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    (thompsonPresentedEndomorphismHom f x₀ hf).comp ThompsonFInfinitePresented.shift =
      f.comp (thompsonPresentedEndomorphismHom f x₀ hf) := by
  ext k
  simp [Function.iterate_succ_apply']

@[simp, grind =] theorem thompsonPresentedEndomorphismHom_shift_apply {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (w : ThompsonFInfinitePresented) :
    thompsonPresentedEndomorphismHom f x₀ hf (ThompsonFInfinitePresented.shift w) =
      f (thompsonPresentedEndomorphismHom f x₀ hf w) :=
  DFunLike.congr_fun (thompsonPresentedEndomorphismHom_shift f x₀ hf) w

/-- Canonical homomorphism $e : F \to* G$ from `ThompsonGroupFReal` to $G$ associated to an
endomorphism $f : G \to* G$ satisfying $f(f(x)) = x_0^{-1} f(x) x_0$, mapping $\gamma_k$ to
$f^k(x_0)$. -/
noncomputable def thompsonEndomorphismHom {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    ThompsonGroupFReal →* G :=
  (thompsonPresentedEndomorphismHom f x₀ hf).comp
    thompsonFInfinitePresentedMulEquivReal.symm.toMonoidHom

theorem thompsonEndomorphismHom_def {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    thompsonEndomorphismHom f x₀ hf =
      (thompsonPresentedEndomorphismHom f x₀ hf).comp
        thompsonFInfinitePresentedMulEquivReal.symm.toMonoidHom := by
  rfl

@[simp, grind =] theorem thompsonEndomorphismHom_equiv {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (w : ThompsonFInfinitePresented) :
    thompsonEndomorphismHom f x₀ hf (thompsonFInfinitePresentedMulEquivReal w) =
      thompsonPresentedEndomorphismHom f x₀ hf w := by
  simp [thompsonEndomorphismHom_def]

@[simp, grind =] theorem thompsonEndomorphismHom_gamma {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) (k : ℕ) :
    thompsonEndomorphismHom f x₀ hf (ThompsonGroupFReal.gamma k) = (f^[k]) x₀ := by
  rw [← thompsonFInfinitePresentedMulEquivReal_of, thompsonEndomorphismHom_equiv,
    thompsonPresentedEndomorphismHom_of]

@[simp] theorem thompsonEndomorphismHom_sigma {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    thompsonEndomorphismHom f x₀ hf ThompsonGroupFReal.sigma = x₀ := by
  rw [← ThompsonGroupFReal.gamma_zero, thompsonEndomorphismHom_gamma, Function.iterate_zero_apply]

@[simp] theorem thompsonEndomorphismHom_tau {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    thompsonEndomorphismHom f x₀ hf ThompsonGroupFReal.tau = f x₀ := by
  rw [← ThompsonGroupFReal.gamma_one, thompsonEndomorphismHom_gamma, Function.iterate_one]

/-- The canonical Thompson homomorphism intertwines `ThompsonGroupFReal.shift` with $f$. -/
theorem thompsonEndomorphismHom_shift {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) :
    (thompsonEndomorphismHom f x₀ hf).comp ThompsonGroupFReal.shift =
      f.comp (thompsonEndomorphismHom f x₀ hf) := by
  apply thompsonGroupFReal_hom_ext
  intro k
  simp [Function.iterate_succ_apply']

@[simp, grind =] theorem thompsonEndomorphismHom_shift_apply {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (u : ThompsonGroupFReal) :
    thompsonEndomorphismHom f x₀ hf (ThompsonGroupFReal.shift u) =
      f (thompsonEndomorphismHom f x₀ hf u) :=
  DFunLike.congr_fun (thompsonEndomorphismHom_shift f x₀ hf) u

@[simp, grind =] theorem thompsonEndomorphismHom_shift_iterate {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (k : ℕ) (u : ThompsonGroupFReal) :
    thompsonEndomorphismHom f x₀ hf ((ThompsonGroupFReal.shift^[k]) u) =
      (f^[k]) (thompsonEndomorphismHom f x₀ hf u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      thompsonEndomorphismHom_shift_apply, ih]

/-- Naturality of `thompsonEndomorphismHom` under equivariant group homomorphisms. -/
theorem thompsonEndomorphismHom_comp_left {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (f : G →* G) (f' : H →* H) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (hf' : ∀ y : H, f' (f' y) = (φ x₀)⁻¹ * f' y * φ x₀)
    (hcomm : ∀ x : G, φ (f x) = f' (φ x)) :
    φ.comp (thompsonEndomorphismHom f x₀ hf) =
      thompsonEndomorphismHom f' (φ x₀) hf' := by
  apply thompsonGroupFReal_hom_ext
  intro k
  simp only [MonoidHom.comp_apply, thompsonEndomorphismHom_gamma]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]

/-- Repaired $\mathbb{N}$-power conjugation identity: for $i < m$ and any $k \in \mathbb{N}$,
$(x_i^k)^{-1} f^m(x) x_i^k = f^{m + k}(x)$. -/
theorem superConjugation_nat {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) {i m : ℕ} (him : i < m)
    (k : ℕ) (x : G) :
    ((f^[i]) x₀ ^ k)⁻¹ * (f^[m]) x * ((f^[i]) x₀ ^ k) = (f^[m + k]) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((f^[i]) x₀ ^ (k + 1))⁻¹ * (f^[m]) x * ((f^[i]) x₀ ^ (k + 1)) =
        ((f^[i]) x₀)⁻¹ * (((f^[i]) x₀ ^ k)⁻¹ * (f^[m]) x * ((f^[i]) x₀ ^ k)) *
          (f^[i]) x₀ := by
      rw [pow_succ]
      group
    rw [h1, ih, generalConjugation f x₀ hf (by omega : i < m + k), Nat.add_assoc]

/-- Repaired $\mathbb{Z}$-power conjugation identity: for $i < m$ and any $k \in \mathbb{N}$,
$x_i^{-k} f^m(x) x_i^k = f^{m + k}(x)$. -/
theorem superConjugation {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀) {i m : ℕ} (him : i < m)
    (k : ℕ) (x : G) :
    ((f^[i]) x₀) ^ (-(k : ℤ)) * (f^[m]) x * ((f^[i]) x₀) ^ (k : ℤ) = (f^[m + k]) x := by
  rw [zpow_neg, zpow_natCast]
  exact superConjugation_nat f x₀ hf him k x

/-- Counterexample on `(ThompsonGroupFReal, shift, gamma 0)` showing that the printed
right-hand exponent $m + (i + 1) k$ fails at $i = 1 < 2 = m$, $k = 1 \ge 1$, and
$x = \gamma_0$. -/
theorem superConjugation_printed_exponent_counterexample :
    (∀ u : ThompsonGroupFReal,
      ThompsonGroupFReal.shift (ThompsonGroupFReal.shift u) =
        (ThompsonGroupFReal.gamma 0)⁻¹ * ThompsonGroupFReal.shift u *
          ThompsonGroupFReal.gamma 0) ∧
    (1 : ℕ) < 2 ∧ (1 : ℕ) ≤ 1 ∧
    ((ThompsonGroupFReal.shift^[1]) (ThompsonGroupFReal.gamma 0)) ^ (-(1 : ℤ)) *
        (ThompsonGroupFReal.shift^[2]) (ThompsonGroupFReal.gamma 0) *
        ((ThompsonGroupFReal.shift^[1]) (ThompsonGroupFReal.gamma 0)) ^ (1 : ℤ) ≠
      (ThompsonGroupFReal.shift^[2 + (1 + 1) * 1]) (ThompsonGroupFReal.gamma 0) := by
  refine ⟨thompsonShift_conj_zero, by omega, le_rfl, ?_⟩
  simpa [zpow_one] using generalConjugation_printed_exponent_counterexample.2.2

/-! ### 4. Idempotent conjugates from range membership and non-injective Thompson maps
(Corollary 3.6 and Lemma 3.7) -/

private def iterateEndHom {G : Type*} [Group G] (f : G →* G) : ℕ → (G →* G)
  | 0 => MonoidHom.id G
  | n + 1 => f.comp (iterateEndHom f n)

private theorem iterateEndHom_apply {G : Type*} [Group G] (f : G →* G) (n : ℕ) (x : G) :
    iterateEndHom f n x = (f^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterateEndHom, MonoidHom.comp_apply, ih, Function.iterate_succ_apply']

private theorem pow_mem_range_iterate_of_mem_succ {G : Type*} [Group G]
    (f : G →* G) (x₀ : G) (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (i k : ℕ) (hmem : ((f^[i]) x₀) ^ k ∈ Set.range (f^[i + 1])) :
    ∀ m : ℕ, 1 ≤ m → ((f^[i]) x₀) ^ k ∈ Set.range (f^[i + m]) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hmem
  | succ m hm ih =>
    rcases ih with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hconj := generalConjugation f x₀ hf (by omega : i < i + m) z
    rw [hz] at hconj
    have hcomm : ((f^[i]) x₀)⁻¹ * ((f^[i]) x₀) ^ k * (f^[i]) x₀ = ((f^[i]) x₀) ^ k := by
      have hc : Commute ((f^[i]) x₀) (((f^[i]) x₀) ^ k) := (Commute.refl _).pow_right k
      rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
    rw [hcomm] at hconj
    simpa [Nat.add_assoc] using hconj.symm

/-- If $f : G \to* G$ satisfies $f(f(x)) = x_0^{-1} f(x) x_0$ for all $x \in G$ and
$f^i(x_0)^k \in \mathrm{im}(f^{i+1})$ for some $k \ge 1$ and $i \in \mathbb{N}$, then some
positive iterate $f^n$ ($n \ge 1$) is conjugate to an idempotent endomorphism $g : G \to* G$
satisfying $g \circ g = g$. -/
theorem basicIdempotentResult {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (hmem : ∃ k i : ℕ, 1 ≤ k ∧ ((f^[i]) x₀) ^ k ∈ Set.range (f^[i + 1])) :
    ∃ (n : ℕ) (g : G →* G) (y : G),
      1 ≤ n ∧ (∀ x : G, g x = y * (f^[n]) x * y⁻¹) ∧ g.comp g = g := by
  rcases hmem with ⟨k, i, hk, hrange⟩
  let n : ℕ := k * (i + 1)
  have hn_ge : i + 1 ≤ n := by
    simpa [n] using Nat.mul_le_mul_right (i + 1) hk
  have hn_pos : 1 ≤ n := by omega
  have hin : i < n := by omega
  have hrange_n : ((f^[i]) x₀) ^ k ∈ Set.range (f^[n]) := by
    have h := pow_mem_range_iterate_of_mem_succ f x₀ hf i k hrange (n - i) (by omega)
    rwa [Nat.add_sub_of_le (le_of_lt hin)] at h
  rcases hrange_n with ⟨z, hz⟩
  let fn : G →* G := iterateEndHom f n
  let w₀ : G := (f^[i]) x₀ ^ n
  let y : G := z ^ (i + 1)
  have hfn_conj : ∀ x : G, fn (fn x) = w₀⁻¹ * fn x * w₀ := by
    intro x
    rw [iterateEndHom_apply, iterateEndHom_apply, ← Function.iterate_add_apply]
    exact (superConjugation_nat f x₀ hf hin n x).symm
  have hw₀ : w₀ = fn y := by
    dsimp only [fn, w₀, y]
    rw [map_pow, iterateEndHom_apply, hz, ← pow_mul]
  obtain ⟨g, hg_apply, hg_idem⟩ := l2HellerFreyd fn w₀ y hfn_conj hw₀
  exact ⟨n, g, y, hn_pos, fun x ↦ by rw [hg_apply, iterateEndHom_apply], hg_idem⟩

/-- Freyd–Heller algebraic criterion: if $f : G \to* G$ satisfies $f(f(x)) = x_0^{-1} f(x) x_0$
for all $x \in G$ and the canonical homomorphism $e : F \to* G$ from Thompson's group is not
injective, then some positive iterate $f^n$ ($n \ge 1$) is conjugate to an idempotent
endomorphism $g : G \to* G$ satisfying $g \circ g = g$. -/
theorem t1HellerFreyd {G : Type*} [Group G] (f : G →* G) (x₀ : G)
    (hf : ∀ x : G, f (f x) = x₀⁻¹ * f x * x₀)
    (hne : ¬ Function.Injective (thompsonEndomorphismHom f x₀ hf)) :
    ∃ (n : ℕ) (g : G →* G) (y : G),
      1 ≤ n ∧ (∀ x : G, g x = y * (f^[n]) x * y⁻¹) ∧ g.comp g = g := by
  let e := thompsonEndomorphismHom f x₀ hf
  rw [injective_iff_map_eq_one] at hne
  push Not at hne
  rcases hne with ⟨u, heu, hu_ne⟩
  have heu' : e u = 1 := heu
  obtain ⟨i, m, b, _, hm_ne, hconj⟩ := l4HellerFreyd hu_ne
  rcases isConj_iff.mp hconj with ⟨c, hc⟩
  have hw_ker : e (ThompsonGroupFReal.gamma i ^ m *
      (ThompsonGroupFReal.shift^[i + 1]) b) = 1 := by
    have hcu : e (c * u * c⁻¹) = 1 := by simp [heu']
    rwa [hc] at hcu
  rw [map_mul, map_zpow, thompsonEndomorphismHom_gamma,
    thompsonEndomorphismHom_shift_iterate] at hw_ker
  let fn : G →* G := iterateEndHom f (i + 1)
  have hzpow : ((f^[i]) x₀) ^ m = fn (e b)⁻¹ := by
    rw [map_inv, iterateEndHom_apply]
    exact eq_inv_of_mul_eq_one_left hw_ker
  refine basicIdempotentResult f x₀ hf ⟨m.natAbs, i,
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm_ne), ?_⟩
  rcases Int.natAbs_eq m with hm_pos | hm_neg
  · refine ⟨(e b)⁻¹, ?_⟩
    rw [← iterateEndHom_apply, ← zpow_natCast, ← hm_pos, hzpow]
  · refine ⟨e b, ?_⟩
    have hm' : m = -(m.natAbs : ℤ) := by omega
    rw [hm', zpow_neg, zpow_natCast] at hzpow
    rw [← iterateEndHom_apply]
    exact inv_injective (by simpa [map_inv] using hzpow.symm)

/-! ### 5. Local-to-global conjugation of endomorphisms of free groups (Lemma 5.5) -/

private theorem freeGroup_mk_eq_of_zpow_of_forall_fst {S : Type*} (a : S) :
    ∀ L : List (S × Bool), (∀ p ∈ L, p.1 = a) →
      ∃ k : ℤ, FreeGroup.mk L = FreeGroup.of a ^ k
  | [], _ => ⟨0, by simp [FreeGroup.one_eq_mk]⟩
  | (c, dir) :: tl, hL => by
    have hc : c = a := hL (c, dir) List.mem_cons_self
    rcases hc with rfl
    obtain ⟨k, hk⟩ := freeGroup_mk_eq_of_zpow_of_forall_fst c tl
      (fun p hp ↦ hL p (List.mem_cons_of_mem _ hp))
    have hcons : FreeGroup.mk ((c, dir) :: tl) =
        FreeGroup.mk [(c, dir)] * FreeGroup.mk tl := by
      rw [← List.singleton_append, ← FreeGroup.mul_mk]
    cases dir
    · refine ⟨-1 + k, ?_⟩
      have hinv : FreeGroup.mk [(c, false)] = (FreeGroup.of c)⁻¹ := by
        change FreeGroup.mk (FreeGroup.invRev [(c, true)]) = _
        rw [← FreeGroup.inv_mk]
        rfl
      rw [hcons, hinv, hk, zpow_add, zpow_neg_one]
    · refine ⟨1 + k, ?_⟩
      rw [hcons, show FreeGroup.mk [(c, true)] = FreeGroup.of c from rfl, hk,
        zpow_add, zpow_one]

private theorem freeGroup_eq_of_zpow_of_commute {S : Type*} {a : S} {w : FreeGroup S}
    (hw : FreeGroup.of a * w = w * FreeGroup.of a) :
    ∃ k : ℤ, w = FreeGroup.of a ^ k := by
  classical
  have hall : ∀ p ∈ w.toWord, p.1 = a := by
    intro p hp
    by_contra hne
    have hmul_r := FreeGroup.idxOf_toWord_mul_of_eq w hne hp
    have hmul_l := FreeGroup.idxOf_toWord_of_mul_eq w hne
    rw [hw, hmul_r] at hmul_l
    split_ifs at hmul_l with hhead
    · cases hword : w.toWord with
      | nil => simp [hword] at hhead
      | cons hd tl =>
        rw [hword, List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rw [hword] at hp hmul_l
        have hp_ne : (a, false) ≠ p := fun h ↦ hne (congrArg Prod.fst h).symm
        have hpos : 0 < List.idxOf p ((a, false) :: tl) := by
          rw [List.idxOf_cons_ne _ hp_ne]
          omega
        omega
    · omega
  obtain ⟨k, hk⟩ := freeGroup_mk_eq_of_zpow_of_forall_fst a w.toWord hall
  exact ⟨k, by rwa [FreeGroup.mk_toWord] at hk⟩

private theorem freeGroup_conjugate_id_aux.{u} {S : Type u} (f : FreeGroup S →* FreeGroup S)
    (hfin : ∀ (r : ℕ) (g : FreeGroup (Fin r) →* FreeGroup S),
      ∃ b : FreeGroup S, ∀ y : FreeGroup (Fin r), f (g y) = b⁻¹ * g y * b) :
    ∃ b : FreeGroup S, ∀ x : FreeGroup S, f x = b⁻¹ * x * b := by
  by_cases hS : Finite S
  · obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    let φ : FreeGroup (Fin r) ≃* FreeGroup S := FreeGroup.freeGroupCongr e.symm
    obtain ⟨b, hb⟩ := hfin r φ.toMonoidHom
    refine ⟨b, fun x ↦ ?_⟩
    simpa using hb (φ.symm x)
  · have : Infinite S := not_finite_iff_infinite.mp hS
    obtain ⟨z⟩ := Infinite.nonempty S
    obtain ⟨az, haz⟩ := hfin 1 (FreeGroup.lift fun _ : Fin 1 ↦ FreeGroup.of z)
    have hfz : f (FreeGroup.of z) = az⁻¹ * FreeGroup.of z * az := by
      simpa using haz (FreeGroup.of 0)
    let h : FreeGroup S →* FreeGroup S := (MulAut.conj az).toMonoidHom.comp f
    have h_apply : ∀ x : FreeGroup S, h x = az * f x * az⁻¹ := fun _ ↦ rfl
    have hhz : h (FreeGroup.of z) = FreeGroup.of z := by
      rw [h_apply, hfz]
      group
    have hh_fin : ∀ (r : ℕ) (g : FreeGroup (Fin r) →* FreeGroup S),
        ∃ b : FreeGroup S, ∀ y : FreeGroup (Fin r), h (g y) = b⁻¹ * g y * b := by
      intro r g
      obtain ⟨b, hb⟩ := hfin r g
      refine ⟨b * az⁻¹, fun y ↦ ?_⟩
      rw [h_apply, hb y]
      group
    obtain ⟨s₀, hs₀⟩ := exists_ne z
    obtain ⟨b₀, hb₀⟩ := hh_fin 2 (FreeGroup.lift ![FreeGroup.of z, FreeGroup.of s₀])
    have hb₀_comm : FreeGroup.of z * b₀ = b₀ * FreeGroup.of z := by
      have h0 : h (FreeGroup.of z) = b₀⁻¹ * FreeGroup.of z * b₀ := by
        simpa using hb₀ (FreeGroup.of 0)
      rw [hhz] at h0
      calc
        FreeGroup.of z * b₀ = b₀ * (b₀⁻¹ * FreeGroup.of z * b₀) := by group
        _ = b₀ * FreeGroup.of z := by rw [← h0]
    obtain ⟨k₀, rfl⟩ := freeGroup_eq_of_zpow_of_commute hb₀_comm
    have hhs₀ : h (FreeGroup.of s₀) =
        (FreeGroup.of z ^ k₀)⁻¹ * FreeGroup.of s₀ * FreeGroup.of z ^ k₀ := by
      simpa using hb₀ (FreeGroup.of 1)
    have hgen : ∀ s : S, h (FreeGroup.of s) =
        (FreeGroup.of z ^ k₀)⁻¹ * FreeGroup.of s * FreeGroup.of z ^ k₀ := by
      intro s
      by_cases hsz : s = z
      · subst hsz
        rw [hhz]
        have hc : Commute (FreeGroup.of s) (FreeGroup.of s ^ k₀) :=
          (Commute.refl _).zpow_right k₀
        rw [mul_assoc, hc.eq, inv_mul_cancel_left]
      · by_cases hss₀ : s = s₀
        · subst hss₀
          exact hhs₀
        · obtain ⟨c, hc⟩ := hh_fin 3
            (FreeGroup.lift ![FreeGroup.of z, FreeGroup.of s₀, FreeGroup.of s])
          have hc_comm : FreeGroup.of z * c = c * FreeGroup.of z := by
            have h0 : h (FreeGroup.of z) = c⁻¹ * FreeGroup.of z * c := by
              simpa using hc (FreeGroup.of 0)
            rw [hhz] at h0
            calc
              FreeGroup.of z * c = c * (c⁻¹ * FreeGroup.of z * c) := by group
              _ = c * FreeGroup.of z := by rw [← h0]
          obtain ⟨m, rfl⟩ := freeGroup_eq_of_zpow_of_commute hc_comm
          have hc1 : h (FreeGroup.of s₀) =
              (FreeGroup.of z ^ m)⁻¹ * FreeGroup.of s₀ * FreeGroup.of z ^ m := by
            simpa using hc (FreeGroup.of 1)
          have hdiff_comm : FreeGroup.of s₀ * FreeGroup.of z ^ (k₀ - m) =
              FreeGroup.of z ^ (k₀ - m) * FreeGroup.of s₀ := by
            have heq := hhs₀.symm.trans hc1
            rw [zpow_sub]
            calc
              FreeGroup.of s₀ * (FreeGroup.of z ^ k₀ * (FreeGroup.of z ^ m)⁻¹)
                = FreeGroup.of z ^ k₀ *
                    ((FreeGroup.of z ^ k₀)⁻¹ * FreeGroup.of s₀ * FreeGroup.of z ^ k₀) *
                    (FreeGroup.of z ^ m)⁻¹ := by group
              _ = FreeGroup.of z ^ k₀ *
                    ((FreeGroup.of z ^ m)⁻¹ * FreeGroup.of s₀ * FreeGroup.of z ^ m) *
                    (FreeGroup.of z ^ m)⁻¹ := by rw [heq]
              _ = FreeGroup.of z ^ k₀ * (FreeGroup.of z ^ m)⁻¹ * FreeGroup.of s₀ := by group
          obtain ⟨n, hn⟩ := freeGroup_eq_of_zpow_of_commute hdiff_comm
          have hkm : k₀ - m = 0 :=
            (FreeGroup.eq_of_of_zpow_eq_of_zpow hs₀.symm hn).1
          have hm_eq : m = k₀ := by omega
          subst hm_eq
          simpa using hc (FreeGroup.of 2)
    let conjHom : FreeGroup S →* FreeGroup S :=
      conjEndomorphism (MonoidHom.id (FreeGroup S)) ((FreeGroup.of z ^ k₀)⁻¹)
    have hconj_apply : ∀ x : FreeGroup S,
        conjHom x = (FreeGroup.of z ^ k₀)⁻¹ * x * FreeGroup.of z ^ k₀ := by
      intro x
      simp [conjHom]
    have hh_eq : h = conjHom := by
      ext s
      rw [hconj_apply]
      exact hgen s
    refine ⟨FreeGroup.of z ^ k₀ * az, fun x ↦ ?_⟩
    have hx : az * f x * az⁻¹ = (FreeGroup.of z ^ k₀)⁻¹ * x * FreeGroup.of z ^ k₀ := by
      rw [← h_apply, hh_eq, hconj_apply]
    calc
      f x = az⁻¹ * (az * f x * az⁻¹) * az := by group
      _ = az⁻¹ * ((FreeGroup.of z ^ k₀)⁻¹ * x * FreeGroup.of z ^ k₀) * az := by rw [hx]
      _ = (FreeGroup.of z ^ k₀ * az)⁻¹ * x * (FreeGroup.of z ^ k₀ * az) := by group

/-- If $f : G \to* G$ is an endomorphism of a free group $G$ whose precomposition with every
homomorphism $g : \mathrm{FreeGroup}(\mathrm{Fin}\, r) \to* G$ is conjugate to $g$, then $f$ is
globally conjugate to $\mathrm{id}_G$. -/
theorem freeGroupEndomorphism_conjugate_id_of_fin.{u} {G : Type u} [Group G] [IsFreeGroup G]
    (f : G →* G)
    (hfin : ∀ (r : ℕ) (g : FreeGroup (Fin r) →* G),
      ∃ b : G, ∀ y : FreeGroup (Fin r), f (g y) = b⁻¹ * g y * b) :
    ∃ b : G, ∀ x : G, f x = b⁻¹ * x * b := by
  let e : FreeGroup (IsFreeGroup.Generators G) ≃* G := IsFreeGroup.mulEquiv G
  let f' : FreeGroup (IsFreeGroup.Generators G) →* FreeGroup (IsFreeGroup.Generators G) :=
    e.symm.toMonoidHom.comp (f.comp e.toMonoidHom)
  obtain ⟨b', hb'⟩ := freeGroup_conjugate_id_aux f' fun r g ↦ by
    obtain ⟨b, hb⟩ := hfin r (e.toMonoidHom.comp g)
    refine ⟨e.symm b, fun y ↦ ?_⟩
    apply e.injective
    simp only [f', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      map_mul, map_inv]
    exact hb y
  refine ⟨e b', fun x ↦ ?_⟩
  have hx := congrArg e (hb' (e.symm x))
  simpa [f'] using hx

/-- If $f : G \to* G$ is an endomorphism of a free group $G$ such that for every homomorphism
$g : H \to* G$ from a finitely generated free group $H$ the composition $f \circ g$ is
conjugate to $g$, then $f$ is conjugate to $\mathrm{id}_G$. -/
theorem freeGroupEndomorphism_conjugate_id.{u} {G : Type u} [Group G] [IsFreeGroup G]
    (f : G →* G)
    (hfg : ∀ (H : Type u) [Group H] [IsFreeGroup H] [Group.FG H] (g : H →* G),
      ∃ b : G, ∀ y : H, f (g y) = b⁻¹ * g y * b) :
    ∃ b : G, ∀ x : G, f x = b⁻¹ * x * b := by
  refine freeGroupEndomorphism_conjugate_id_of_fin f fun r g ↦ ?_
  let e : FreeGroup (ULift.{u} (Fin r)) ≃* FreeGroup (Fin r) :=
    FreeGroup.freeGroupCongr Equiv.ulift
  obtain ⟨b, hb⟩ := hfg (FreeGroup (ULift.{u} (Fin r))) (g.comp e.toMonoidHom)
  refine ⟨b, fun y ↦ ?_⟩
  simpa using hb (e.symm y)

end Papers.arxiv_2408_02785
