module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2408_15592.LatticeMinimal
public import Papers.arxiv_2408_15592.QBinomialBounds
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Preorder.Finite

/-!
# Outer and Poset-Metric $r$-Minimal Codes

This module formalizes outer $r$-minimal codes and poset-metric $r$-minimal codes within the
lattice-support framework under standard Lean axioms:

1. **Outer $r$-minimal codes**: for a finite-dimensional field extension $\mathbb{P}/R$ of degree
   $m = \dim_R \mathbb{P}$ and block length $t \in \mathbb{N}$, the product subspace lattice
   $Y = \{U \le_R \mathbb{P}\}^t$ has finite length $m t$ with rank function
   $\mathrm{rk}(L_1, \dots, L_t) = \sum_{i=1}^t \dim_R L_i$. The coordinatewise span support
   $\sigma(\alpha) = (R \alpha_1, \dots, R \alpha_t)$ is sublinear and satisfies
   $\mu(L) = \prod_{i=1}^t L_i$, $\dim_R \mu(L) = \mathrm{rk}(L)$, and
   $\lambda(B)_i = \langle \{\beta_i \mid \beta \in B\} \rangle_R$. For a $\mathbb{P}$-linear code
   $C \le_{\mathbb{P}} \mathbb{P}^t$ of $\mathbb{P}$-dimension $k$ with generator matrix
   $G \in M_{k \times t}(\mathbb{P})$ and scaled column set
   $S = \{b \beta \mid b \in \mathbb{P},\, \beta \in \mathrm{col}(G)\}$, $C$ viewed as an
   $R$-subspace is outer $r$-minimal (for $r \le m k$, and in particular for $r \le k$) if and only
   if $S$ is a cutting $r$-blocking set of the $R$-vector space $\mathbb{P}^k$.
2. **Poset-metric $r$-minimal codes**: for a field $R$ and a finite poset $\iota$ of cardinality
   $n$, the lattice `LowerSet ι` of order ideals of $\iota$ has finite length $n$ with rank
   function $\mathrm{rk}(I) = |I|$. The poset support
   $\sigma(\alpha) = \{i \in \iota \mid \exists j \in \iota,\, \alpha_j \neq 0 \wedge i \le j\}$
   is sublinear, satisfies $\dim_R \mu(I) = \mathrm{rk}(I)$, and induces poset-minimal subcodes
   (`IsPosetMinimalIn`) and poset $r$-minimal codes (`IsPosetMinimalCode`). Given a generator
   matrix $G \in M_{k \times \iota}(R)$ of $C \le_R R^\iota$ with $\dim_R C = k$, we establish the
   dual-column span characterizations of poset-minimal subcodes and poset $r$-minimal codes, prove
   that when $\iota$ is an antichain the characterization reduces to `IsCuttingBlockingSet` on the
   columns of $G$, and exhibit concrete witnesses separating chain posets from antichains and
   instantiating non-antichain poset $1$-minimal codes.

## Main declarations

* `LatticeSupport.hasLatticeLength_outer`, `LatticeSupport.latticeRk_outer`,
  `LatticeSupport.outerWordSupport`, `LatticeSupport.isSublinearSupport_outerWordSupport`,
  `LatticeSupport.supportSubmodule_outerWordSupport_eq_pi`,
  `LatticeSupport.finrank_supportSubmodule_outerWordSupport`,
  `LatticeSupport.setSupport_outerWordSupport_apply`: outer support lattice and support identities.
* `LatticeSupport.IsOuterMinimalIn`, `LatticeSupport.IsOuterMinimalCode`,
  `LatticeSupport.isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet`,
  `LatticeSupport.isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet_of_le`: outer
  $r$-minimality and its equivalence with cutting $r$-blocking sets in $\mathbb{P}^k$.
* `LatticeSupport.hasLatticeLength_lowerSet`, `LatticeSupport.latticeRk_lowerSet`,
  `LatticeSupport.posetWordSupport`, `LatticeSupport.isSublinearSupport_posetWordSupport`,
  `LatticeSupport.mem_supportSubmodule_posetWordSupport_iff`,
  `LatticeSupport.finrank_supportSubmodule_posetWordSupport`,
  `LatticeSupport.mem_setSupport_posetWordSupport_iff`: order-ideal lattice and poset support API.
* `LatticeSupport.IsPosetMinimalIn`, `LatticeSupport.IsPosetMinimalCode`,
  `LatticeSupport.isPosetMinimalIn_map_vecMulLinear_iff`, `LatticeSupport.isPosetMinimalCode_iff`,
  `LatticeSupport.isPosetMinimalCode_iff_isCuttingBlockingSet_of_antichain`: poset $r$-minimal
  dual-column characterizations and antichain specialization.
* `LatticeSupport.not_isPosetMinimalCode_simplex_fin_three`,
  `LatticeSupport.exists_nonAntichain_isPosetMinimalCode`: sharpness and non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2408.15592v1`, Section 3.1, lines 405–431):
  * Example 3.5 (lines 407–413): `hasLatticeLength_outer`, `latticeRk_outer`, `outerWordSupport`,
    `isSublinearSupport_outerWordSupport`, `supportSubmodule_outerWordSupport_eq_pi`,
    `finrank_supportSubmodule_outerWordSupport`, `setSupport_outerWordSupport_apply`,
    `IsOuterMinimalIn`, `IsOuterMinimalCode`,
    `isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet`,
    `isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet_of_le`.
  * Example 3.6 (lines 420–430), including `[28, Proposition 1.1]` and Equations (3.7)–(3.8):
    `hasLatticeLength_lowerSet`, `latticeRk_lowerSet`, `posetWordSupport`,
    `isSublinearSupport_posetWordSupport`, `finrank_supportSubmodule_posetWordSupport`,
    `mem_setSupport_posetWordSupport_iff`, `IsPosetMinimalIn`, `IsPosetMinimalCode`,
    `isPosetMinimalIn_map_vecMulLinear_iff`, `isPosetMinimalCode_iff`,
    `isPosetMinimalCode_iff_isCuttingBlockingSet_of_antichain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15592

namespace LatticeSupport

/-! ### Graded finite-length poset helper and generator-matrix injectivity -/

section Helpers

private lemma exists_chain_of_step {Y : Type*} [PartialOrder Y] {f : Y → ℕ}
    (hstep : ∀ y : Y, 1 ≤ f y → ∃ w : Y, w < y ∧ f w = f y - 1) :
    ∀ (k : ℕ) (y : Y), f y = k →
      ∃ I : Set Y, IsChain (· ≤ ·) I ∧ IsGreatest I y ∧ I.Finite ∧ I.ncard = k + 1
  | 0, y, _ => ⟨{y}, Set.subsingleton_singleton.isChain, isGreatest_singleton,
      Set.finite_singleton y, Set.ncard_singleton y⟩
  | k + 1, y, hy => by
    obtain ⟨w, hwy, hfw⟩ := hstep y (by omega)
    obtain ⟨I', hI'c, hI'max, hI'fin, hI'card⟩ := exists_chain_of_step hstep k w (by omega)
    have hyI' : y ∉ I' := fun hy_mem ↦ (hI'max.2 hy_mem).not_gt hwy
    refine ⟨insert y I', hI'c.insert fun z hz _ ↦ Or.inr ((hI'max.2 hz).trans hwy.le),
      ⟨Set.mem_insert y I', ?_⟩, hI'fin.insert y,
      by rw [Set.ncard_insert_of_notMem hyI' hI'fin, hI'card]⟩
    rintro z (rfl | hz); exacts [le_rfl, (hI'max.2 hz).trans hwy.le]

private lemma chain_finite_and_ncard_le_of_strictMono {Y : Type*} [PartialOrder Y] {f : Y → ℕ}
    (hf_mono : ∀ ⦃u v : Y⦄, u < v → f u < f v) {m : ℕ} {I : Set Y}
    (hI : IsChain (· ≤ ·) I) (hle : ∀ x ∈ I, f x ≤ m) : I.Finite ∧ I.ncard ≤ m + 1 := by
  have hinj : Set.InjOn f I := fun x hx y hy hxy ↦ by
    by_contra hne
    exact (hI hx hy hne).elim (fun h ↦ (hf_mono (h.lt_of_ne hne)).ne hxy)
      (fun h ↦ (hf_mono (h.lt_of_ne (Ne.symm hne))).ne hxy.symm)
  have hsub : f '' I ⊆ (Finset.range (m + 1) : Set ℕ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle x hx)))
  refine ⟨((Finset.finite_toSet _).subset hsub).of_finite_image hinj, ?_⟩
  calc I.ncard = (f '' I).ncard := hinj.ncard_image.symm
    _ ≤ ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = m + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

private lemma hasLatticeLength_and_latticeRk_of_strictMono {Y : Type*} [PartialOrder Y]
    {f : Y → ℕ} {n : ℕ} (hf_mono : ∀ ⦃u v : Y⦄, u < v → f u < f v) (hf_le : ∀ y : Y, f y ≤ n)
    (hstep : ∀ y : Y, 1 ≤ f y → ∃ w : Y, w < y ∧ f w = f y - 1) (htop : ∃ y : Y, f y = n) :
    HasLatticeLength Y n ∧ ∀ y : Y, latticeRk y = f y := by
  refine ⟨(hasLatticeLength_iff n).mpr
    ⟨fun I hI ↦ chain_finite_and_ncard_le_of_strictMono hf_mono hI fun x _ ↦ hf_le x, ?_⟩,
    fun y ↦ ?_⟩
  · obtain ⟨y, hy⟩ := htop
    obtain ⟨I, hIc, _, hIfin, hIcard⟩ := exists_chain_of_step hstep n y hy
    exact ⟨I, hIc, hIfin, hIcard⟩
  · rw [latticeRk_def]
    have hmem := exists_chain_of_step hstep (f y) y rfl
    have hub : ∀ k ∈ {k : ℕ | ∃ I : Set Y,
        IsChain (· ≤ ·) I ∧ IsGreatest I y ∧ I.Finite ∧ I.ncard = k + 1}, k ≤ f y := by
      rintro k ⟨I, hIc, hImax, _, hIcard⟩
      have hle : ∀ x ∈ I, f x ≤ f y := fun x hx ↦
        (hImax.2 hx).eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hf_mono h).le)
      have hbound := (chain_finite_and_ncard_le_of_strictMono hf_mono hIc hle).2; omega
    exact le_antisymm (csSup_le ⟨f y, hmem⟩ hub) (le_csSup ⟨f y, hub⟩ hmem)

private lemma vecMulLinear_injective_of_isGeneratorMatrix {F ι : Type*} [Field F]
    {k : ℕ} {C : Submodule F (ι → F)} (hCk : Module.finrank F C = k) {G : Matrix (Fin k) ι F}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) : Function.Injective G.vecMulLinear := by
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rw [← Matrix.generatedBy_def]; exact (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hnull := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
  rw [hrange, hCk, Module.finrank_fin_fun] at hnull
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end Helpers

/-! ### Outer $r$-minimal codes over finite field extensions -/

section OuterMinimal

private lemma outer_length_and_rk (R P : Type*) [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] (t : ℕ) :
    HasLatticeLength (Fin t → Submodule R P) (Module.finrank R P * t) ∧
      ∀ L : Fin t → Submodule R P, latticeRk L = ∑ i : Fin t, Module.finrank R (L i) := by
  refine hasLatticeLength_and_latticeRk_of_strictMono
    (fun L M hLM ↦ ?_) (fun L ↦ ?_) (fun L hpos ↦ ?_) ⟨⊤, ?_⟩
  · have hnot := hLM.not_ge; rw [Pi.le_def] at hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    exact Finset.sum_lt_sum (fun i _ ↦ Submodule.finrank_mono (hLM.le i))
      ⟨i₀, Finset.mem_univ i₀, Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (hLM.le i₀) fun heq ↦ hi₀ heq.symm.le)⟩
  · calc ∑ i : Fin t, Module.finrank R (L i) ≤ ∑ _i : Fin t, Module.finrank R P :=
        Finset.sum_le_sum fun i _ ↦ Submodule.finrank_le (L i)
      _ = Module.finrank R P * t := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  · have hex : ∃ i₀ : Fin t, 1 ≤ Module.finrank R (L i₀) := by
      by_contra hall; push Not at hall
      have h0 := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ Nat.lt_one_iff.mp (hall i); omega
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨U, hUL, hUdim⟩ := Submodule.exists_le_and_finrank_eq (L i₀)
      (Nat.sub_le (Module.finrank R (L i₀)) 1)
    let W : Fin t → Submodule R P := Function.update L i₀ U
    have hWL_le : W ≤ L := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa [W] using hUL
      · simp [W, hi]
    have hU_lt : U < L i₀ := lt_of_le_of_ne hUL fun heq ↦ by rw [heq] at hUdim; omega
    refine ⟨W, lt_of_le_of_ne hWL_le fun heq ↦ hU_lt.ne (by simpa [W] using congrFun heq i₀), ?_⟩
    have hsum : (∑ i : Fin t, Module.finrank R (W i)) + 1 =
        ∑ i : Fin t, Module.finrank R (L i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have herase : ∑ x ∈ Finset.univ.erase i₀, Module.finrank R (W x) =
          ∑ x ∈ Finset.univ.erase i₀, Module.finrank R (L x) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [show W x = L x from Function.update_of_ne (Finset.ne_of_mem_erase hx) U L]
      have hWi₀ : Module.finrank R (W i₀) = Module.finrank R (L i₀) - 1 := by
        rw [show W i₀ = U from Function.update_self i₀ U L, hUdim]
      rw [herase, hWi₀]; omega
    omega
  · simp [Finset.sum_const, mul_comm]

/-- For a finite-dimensional field extension `P / R` and `t : ℕ`, the product lattice
`Fin t → Submodule R P` has finite length `Module.finrank R P * t`. -/
theorem hasLatticeLength_outer (R P : Type*) [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] (t : ℕ) :
    HasLatticeLength (Fin t → Submodule R P) (Module.finrank R P * t) :=
  (outer_length_and_rk R P t).1

/-- In `Fin t → Submodule R P`, `latticeRk L` equals the sum of the `R`-dimensions of the
components `L i`. -/
@[simp]
theorem latticeRk_outer {R P : Type*} [Field R] [Field P] [Algebra R P] [FiniteDimensional R P]
    {t : ℕ} (L : Fin t → Submodule R P) :
    latticeRk L = ∑ i : Fin t, Module.finrank R (L i) :=
  (outer_length_and_rk R P t).2 L

/-- Outer word support `σ(α) = (R ∙ α_0, ..., R ∙ α_{t-1})` mapping `α : Fin t → P` to the tuple
of `R`-spans of its coordinates. -/
def outerWordSupport (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P] {t : ℕ}
    (α : Fin t → P) : Fin t → Submodule R P :=
  fun i ↦ R ∙ α i

/-- Definitional expansion of `outerWordSupport`. -/
theorem outerWordSupport_def (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P] {t : ℕ}
    (α : Fin t → P) : outerWordSupport R α = fun i ↦ R ∙ α i := by rfl

@[simp, grind =]
theorem outerWordSupport_apply (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P] {t : ℕ}
    (α : Fin t → P) (i : Fin t) : outerWordSupport R α i = R ∙ α i := by rfl

/-- `outerWordSupport R` is a sublinear support on `Fin t → P` over `R`. -/
theorem isSublinearSupport_outerWordSupport (R P : Type*) [Field R] [Field P] [Algebra R P]
    (t : ℕ) : IsSublinearSupport R (outerWordSupport R (P := P) (t := t)) := by
  rw [isSublinearSupport_iff]
  refine ⟨by ext i x; simp, fun α β i ↦ ?_, fun c β i ↦ ?_⟩
  · simp only [outerWordSupport_apply, Pi.add_apply, Pi.sup_apply,
      Submodule.span_singleton_le_iff_mem]
    exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (α i)))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (β i)))
  · simp only [outerWordSupport_apply, Pi.smul_apply, Submodule.span_singleton_le_iff_mem]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (β i))

/-- The support submodule `μ(L)` of `outerWordSupport` equals `Submodule.pi Set.univ L`. -/
theorem supportSubmodule_outerWordSupport_eq_pi (R : Type*) {P : Type*} [Field R] [Field P]
    [Algebra R P] {t : ℕ} (L : Fin t → Submodule R P) :
    supportSubmodule R (outerWordSupport R) (isSublinearSupport_outerWordSupport R P t) L =
      Submodule.pi Set.univ L := by
  ext α; simp [Pi.le_def, Submodule.mem_pi]

/-- For `L : Fin t → Submodule R P`, `dim_R μ(L) = latticeRk L` under `outerWordSupport`. -/
theorem finrank_supportSubmodule_outerWordSupport (R : Type*) {P : Type*} [Field R] [Field P]
    [Algebra R P] [FiniteDimensional R P] {t : ℕ} (L : Fin t → Submodule R P) :
    Module.finrank R (supportSubmodule R (outerWordSupport R)
      (isSublinearSupport_outerWordSupport R P t) L) = latticeRk L := by
  rw [supportSubmodule_outerWordSupport_eq_pi, latticeRk_outer]
  let e : Submodule.pi Set.univ L ≃ₗ[R] ∀ i : Fin t, L i :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- Coordinatewise formula for the set support `λ(B)` under `outerWordSupport`. -/
@[simp]
theorem setSupport_outerWordSupport_apply (R P : Type*) [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] (t : ℕ) (B : Set (Fin t → P)) (i : Fin t) :
    setSupport (hasLatticeLength_outer R P t) (outerWordSupport R) B i =
      Submodule.span R ((fun β : Fin t → P ↦ β i) '' B) := by
  have heq : setSupport (hasLatticeLength_outer R P t) (outerWordSupport R) B =
      fun j ↦ Submodule.span R ((fun β : Fin t → P ↦ β j) '' B) := by
    refine le_antisymm ((setSupport_le_iff _ _).mpr fun β hβ j ↦ ?_)
      fun j ↦ Submodule.span_le.mpr ?_
    · rw [outerWordSupport_apply, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨β, hβ, rfl⟩
    · rintro _ ⟨β, hβ, rfl⟩
      have hle := le_setSupport_of_mem (hasLatticeLength_outer R P t) (outerWordSupport R) hβ j
      rwa [outerWordSupport_apply, Submodule.span_singleton_le_iff_mem] at hle
  exact congrFun heq i

/-- An `R`-submodule `D` is outer minimal in `C` if `D` is `σ`-minimal in `C` with respect to
`outerWordSupport R`. -/
def IsOuterMinimalIn (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] {t : ℕ} (C D : Submodule R (Fin t → P)) : Prop :=
  IsSigmaMinimalSubcode (hasLatticeLength_outer R P t) (outerWordSupport R) C D

/-- Definitional expansion of `IsOuterMinimalIn`. -/
theorem isOuterMinimalIn_def (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] {t : ℕ} (C D : Submodule R (Fin t → P)) :
    IsOuterMinimalIn R C D =
      IsSigmaMinimalSubcode (hasLatticeLength_outer R P t) (outerWordSupport R) C D := by rfl

@[simp, grind =]
theorem isOuterMinimalIn_iff (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] {t : ℕ} {C D : Submodule R (Fin t → P)} :
    IsOuterMinimalIn R C D ↔
      IsSigmaMinimalSubcode (hasLatticeLength_outer R P t) (outerWordSupport R) C D := by rfl

/-- An `R`-linear code `C : Submodule R (Fin t → P)` is outer `r`-minimal if it is
`(outerWordSupport R, r)`-minimal. -/
def IsOuterMinimalCode (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] {t : ℕ} (C : Submodule R (Fin t → P)) (r : ℕ) : Prop :=
  IsSigmaMinimalCode (hasLatticeLength_outer R P t) (outerWordSupport R) C r

/-- Definitional expansion of `IsOuterMinimalCode`. -/
theorem isOuterMinimalCode_def (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] {t : ℕ} (C : Submodule R (Fin t → P)) (r : ℕ) :
    IsOuterMinimalCode R C r =
      IsSigmaMinimalCode (hasLatticeLength_outer R P t) (outerWordSupport R) C r := by rfl

@[simp, grind =]
theorem isOuterMinimalCode_iff (R : Type*) {P : Type*} [Field R] [Field P] [Algebra R P]
    [FiniteDimensional R P] {t : ℕ} {C : Submodule R (Fin t → P)} {r : ℕ} :
    IsOuterMinimalCode R C r ↔
      IsSigmaMinimalCode (hasLatticeLength_outer R P t) (outerWordSupport R) C r := by rfl

section CuttingBlockingCharacterization

section BilinHelpers

variable {R P : Type*} [Field R] [Field P] [Algebra R P] [FiniteDimensional R P]

private noncomputable def extCoordForm : P →ₗ[R] R :=
  (Module.finBasis R P).coord ⟨0, Module.finrank_pos⟩

private lemma extCoordForm_basis_zero :
    extCoordForm (R := R) (P := P) (Module.finBasis R P ⟨0, Module.finrank_pos⟩) = 1 := by
  simp [extCoordForm]

private noncomputable def fieldMulBilin : LinearMap.BilinForm R P :=
  LinearMap.mk₂ R (fun x y ↦ extCoordForm (R := R) (x * y))
    (fun x₁ x₂ y ↦ by rw [add_mul, map_add])
    (fun c x y ↦ by rw [Algebra.smul_mul_assoc, map_smul])
    (fun x y₁ y₂ ↦ by rw [mul_add, map_add])
    (fun c x y ↦ by rw [Algebra.mul_smul_comm, map_smul])

private lemma fieldMulBilin_apply (x y : P) :
    fieldMulBilin (R := R) x y = extCoordForm (R := R) (x * y) := rfl

private lemma isRefl_fieldMulBilin : (fieldMulBilin (R := R) (P := P)).IsRefl :=
  fun x y h ↦ by rwa [fieldMulBilin_apply, mul_comm, ← fieldMulBilin_apply]

private lemma nondegenerate_fieldMulBilin : (fieldMulBilin (R := R) (P := P)).Nondegenerate := by
  have hleft : (fieldMulBilin (R := R) (P := P)).SeparatingLeft := fun x hx ↦ by
    by_contra hx0
    have h := hx (x⁻¹ * Module.finBasis R P ⟨0, Module.finrank_pos⟩)
    rw [fieldMulBilin_apply, mul_inv_cancel_left₀ hx0, extCoordForm_basis_zero] at h
    exact one_ne_zero h
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ isRefl_fieldMulBilin x y (hy x)⟩

private noncomputable def piDotBilin (k : ℕ) : LinearMap.BilinForm R (Fin k → P) :=
  LinearMap.mk₂ R (fun u v ↦ extCoordForm (R := R) (u ⬝ᵥ v))
    (fun u₁ u₂ v ↦ by rw [add_dotProduct, map_add])
    (fun c u v ↦ by
      have h : (c • u) ⬝ᵥ v = c • (u ⬝ᵥ v) := by
        simp only [dotProduct, Pi.smul_apply, Algebra.smul_mul_assoc, Finset.smul_sum]
      rw [h, map_smul])
    (fun u v₁ v₂ ↦ by rw [dotProduct_add, map_add])
    (fun c u v ↦ by
      have h : u ⬝ᵥ (c • v) = c • (u ⬝ᵥ v) := by
        simp only [dotProduct, Pi.smul_apply, Algebra.mul_smul_comm, Finset.smul_sum]
      rw [h, map_smul])

private lemma piDotBilin_apply {k : ℕ} (u v : Fin k → P) :
    piDotBilin (R := R) k u v = extCoordForm (R := R) (u ⬝ᵥ v) := rfl

private lemma piDotBilin_symm {k : ℕ} (u v : Fin k → P) :
    piDotBilin (R := R) k u v = piDotBilin (R := R) k v u := by
  rw [piDotBilin_apply, piDotBilin_apply, dotProduct_comm]

private lemma isRefl_piDotBilin (k : ℕ) : (piDotBilin (R := R) (P := P) k).IsRefl :=
  fun u v h ↦ by rwa [piDotBilin_symm]

private lemma nondegenerate_piDotBilin (k : ℕ) :
    (piDotBilin (R := R) (P := P) k).Nondegenerate := by
  classical
  have hleft : (piDotBilin (R := R) (P := P) k).SeparatingLeft := fun u hu ↦ by
    by_contra hu0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
    have h := hu (Pi.single i ((u i)⁻¹ * Module.finBasis R P ⟨0, Module.finrank_pos⟩))
    rw [piDotBilin_apply, dotProduct_single, mul_inv_cancel_left₀ hi, extCoordForm_basis_zero] at h
    exact one_ne_zero h
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ isRefl_piDotBilin k u v (hv u)⟩

private lemma fieldMulBilin_dotProduct_eq_piDotBilin {k : ℕ} (c : P) (γ v : Fin k → P) :
    fieldMulBilin (R := R) c (γ ⬝ᵥ v) = piDotBilin (R := R) k γ (c • v) := by
  rw [fieldMulBilin_apply, piDotBilin_apply, dotProduct_smul, smul_eq_mul]

private lemma isOuterMinimalIn_map_iff_orthogonal {t k : ℕ} {C : Submodule P (Fin t → P)}
    (hCk : Module.finrank P C = k) {G : Matrix (Fin k) (Fin t) P}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (B : Submodule R (Fin k → P)) :
    IsOuterMinimalIn R (C.restrictScalars R) (B.map (G.vecMulLinear.restrictScalars R)) ↔
      Submodule.span R ({v : Fin k → P | ∃ (b : P) (j : Fin t), b • G.col j = v} ∩
        ((piDotBilin (R := R) (P := P) k).orthogonal B : Set (Fin k → P))) =
          (piDotBilin (R := R) (P := P) k).orthogonal B := by
  let f : (Fin k → P) →ₗ[R] (Fin t → P) := G.vecMulLinear.restrictScalars R
  let D : Submodule R (Fin t → P) := B.map f
  let Φ := piDotBilin (R := R) (P := P) k
  let Ψ := fieldMulBilin (R := R) (P := P)
  let S : Set (Fin k → P) := {v : Fin k → P | ∃ (b : P) (j : Fin t), b • G.col j = v}
  have hinj : Function.Injective f := vecMulLinear_injective_of_isGeneratorMatrix hCk hG
  have hrange : LinearMap.range f = C.restrictScalars R := by
    ext x
    rw [LinearMap.mem_range, Submodule.restrictScalars_mem,
      ← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff]
    rfl
  have hDC : D ≤ C.restrictScalars R := hrange ▸ LinearMap.map_le_range
  rw [isOuterMinimalIn_iff,
    isSigmaMinimalSubcode_iff_inf_supportSubmodule_eq (hasLatticeLength_outer R P t)
      (isSublinearSupport_outerWordSupport R P t) (finrank_supportSubmodule_outerWordSupport R) hDC]
  have hcoord : ∀ (j : Fin t) (c : P),
      c ∈ Ψ.orthogonal (setSupport (hasLatticeLength_outer R P t)
        (outerWordSupport R) (D : Set (Fin t → P)) j) ↔ c • G.col j ∈ Φ.orthogonal B := by
    intro j c
    rw [setSupport_outerWordSupport_apply, LinearMap.BilinForm.mem_orthogonal_iff,
      LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hc γ hγ ↦ ?_, fun hc x hx ↦ ?_⟩
    · have h0 := hc (γ ⬝ᵥ G.col j) (Submodule.subset_span ⟨f γ, ⟨γ, hγ, rfl⟩, rfl⟩)
      rwa [fieldMulBilin_apply, mul_comm, ← fieldMulBilin_apply,
        fieldMulBilin_dotProduct_eq_piDotBilin] at h0
    · refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add, LinearMap.add_apply, hu, hv, add_zero])
        (fun a u _ hu ↦ by rw [map_smul, LinearMap.smul_apply, hu, smul_zero]) hx
      rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      change Ψ (γ ⬝ᵥ G.col j) c = 0
      rw [fieldMulBilin_apply, mul_comm, ← fieldMulBilin_apply,
        fieldMulBilin_dotProduct_eq_piDotBilin]
      exact hc γ hγ
  have hmem_mu : ∀ γ : Fin k → P,
      f γ ∈ supportSubmodule R (outerWordSupport R) (isSublinearSupport_outerWordSupport R P t)
        (setSupport (hasLatticeLength_outer R P t) (outerWordSupport R) (D : Set _)) ↔
      γ ∈ Φ.orthogonal (Submodule.span R (S ∩ (Φ.orthogonal B : Set (Fin k → P)))) := by
    intro γ
    rw [supportSubmodule_outerWordSupport_eq_pi, Submodule.mem_pi]
    simp only [Set.mem_univ, forall_true_left]
    have hj_iff : ∀ j : Fin t,
        (f γ) j ∈ setSupport (hasLatticeLength_outer R P t) (outerWordSupport R) (D : Set _) j ↔
          ∀ b : P, b • G.col j ∈ Φ.orthogonal B → Φ γ (b • G.col j) = 0 := by
      intro j
      let Wj := setSupport (hasLatticeLength_outer R P t) (outerWordSupport R) (D : Set _) j
      have horth_Wj : Ψ.orthogonal (Ψ.orthogonal Wj) = Wj :=
        Ψ.orthogonal_orthogonal nondegenerate_fieldMulBilin isRefl_fieldMulBilin Wj
      change (f γ) j ∈ Wj ↔ _
      rw [← horth_Wj, LinearMap.BilinForm.mem_orthogonal_iff]
      have hval : (f γ) j = γ ⬝ᵥ G.col j := rfl
      exact forall_congr' fun b ↦ imp_congr (hcoord j b)
        (by dsimp only [Ψ, Φ]; rw [hval, fieldMulBilin_dotProduct_eq_piDotBilin])
    simp_rw [hj_iff]
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hγ v hv ↦ ?_, fun hγ j b hbj ↦ ?_⟩
    · refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hv
      rintro _ ⟨⟨b, j, rfl⟩, hbj⟩
      rw [piDotBilin_symm]; exact hγ j b hbj
    · rw [piDotBilin_symm]; exact hγ (b • G.col j) (Submodule.subset_span ⟨⟨b, j, rfl⟩, hbj⟩)
  have hinf_iff :
      C.restrictScalars R ⊓ supportSubmodule R (outerWordSupport R)
        (isSublinearSupport_outerWordSupport R P t)
        (setSupport (hasLatticeLength_outer R P t) (outerWordSupport R) (D : Set _)) = D ↔
      Φ.orthogonal (Submodule.span R (S ∩ (Φ.orthogonal B : Set (Fin k → P)))) = B := by
    refine ⟨fun hinf ↦ ?_, fun horth ↦ ?_⟩
    · ext γ; rw [← hmem_mu]
      refine ⟨fun hμ ↦ ?_, fun hγB ↦ ?_⟩
      · have hmemD : f γ ∈ D := hinf ▸ ⟨hrange ▸ ⟨γ, rfl⟩, hμ⟩
        rcases hmemD with ⟨γ', hγ', hγγ'⟩; exact hinj hγγ' ▸ hγ'
      · have hmemD : f γ ∈ D := ⟨γ, hγB, rfl⟩
        rw [← hinf] at hmemD; exact hmemD.2
    · refine le_antisymm ?_ (le_inf hDC (le_supportSubmodule_setSupport
        (hasLatticeLength_outer R P t) (isSublinearSupport_outerWordSupport R P t) D))
      rintro x ⟨hxC, hxμ⟩
      rw [← hrange] at hxC; rcases hxC with ⟨γ, rfl⟩
      have hxμ' : γ ∈ B := horth ▸ (hmem_mu γ).mp hxμ
      exact ⟨γ, hxμ', rfl⟩
  rw [hinf_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Submodule.span R (S ∩ (Φ.orthogonal B : Set (Fin k → P)))
      _ = Φ.orthogonal (Φ.orthogonal (Submodule.span R (S ∩ (Φ.orthogonal B : Set _)))) :=
        (Φ.orthogonal_orthogonal (nondegenerate_piDotBilin k) (isRefl_piDotBilin k) _).symm
      _ = Φ.orthogonal B := by rw [h]
  · rw [h, Φ.orthogonal_orthogonal (nondegenerate_piDotBilin k) (isRefl_piDotBilin k)]

end BilinHelpers

/-- Let `C : Submodule P (Fin t → P)` have `P`-dimension `k` with generator matrix
`G : Matrix (Fin k) (Fin t) P`. For any `r ≤ Module.finrank R P * k`, `C` viewed as an `R`-linear
code (`C.restrictScalars R`) is outer `r`-minimal if and only if the `P`-scaled column set
`{v | ∃ (b : P) (j : Fin t), b • G.col j = v}` is a cutting `r`-blocking set of `Fin k → P` over
`R`. -/
theorem isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet (R : Type*) {P : Type*}
    [Field R] [Field P] [Algebra R P] [FiniteDimensional R P] {t k : ℕ}
    {C : Submodule P (Fin t → P)} (hCk : Module.finrank P C = k)
    {G : Matrix (Fin k) (Fin t) P} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) {r : ℕ}
    (hr : r ≤ Module.finrank R P * k) :
    IsOuterMinimalCode R (C.restrictScalars R) r ↔
      IsCuttingBlockingSet R {v : Fin k → P | ∃ (b : P) (j : Fin t), b • G.col j = v} r := by
  let f : (Fin k → P) →ₗ[R] (Fin t → P) := G.vecMulLinear.restrictScalars R
  let Φ := piDotBilin (R := R) (P := P) k
  have hinj : Function.Injective f := vecMulLinear_injective_of_isGeneratorMatrix hCk hG
  have hrange : LinearMap.range f = C.restrictScalars R := by
    ext x
    rw [LinearMap.mem_range, Submodule.restrictScalars_mem,
      ← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff]
    rfl
  have hdim_pi : Module.finrank R (Fin k → P) = Module.finrank R P * k := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
  rw [isOuterMinimalCode_iff, isSigmaMinimalCode_iff, isCuttingBlockingSet_iff]
  refine ⟨fun hmin V hVdim ↦ ?_, fun hcut D hDC hDr ↦ ?_⟩
  · let B : Submodule R (Fin k → P) := Φ.orthogonal V
    have hBV : Φ.orthogonal B = V :=
      Φ.orthogonal_orthogonal (nondegenerate_piDotBilin k) (isRefl_piDotBilin k) V
    have hBdim : Module.finrank R B = r := by
      rw [Φ.finrank_orthogonal (nondegenerate_piDotBilin k), hVdim, hdim_pi]; omega
    have hmap_dim : Module.finrank R (B.map f) = r := by
      rw [← (Submodule.equivMapOfInjective f hinj B).finrank_eq, hBdim]
    have hminB : IsOuterMinimalIn R (C.restrictScalars R) (B.map f) :=
      (isOuterMinimalIn_iff R).mpr (hmin (B.map f) (hrange ▸ LinearMap.map_le_range) hmap_dim)
    rwa [isOuterMinimalIn_map_iff_orthogonal hCk hG, hBV] at hminB
  · let B : Submodule R (Fin k → P) := D.comap f
    have hBD : B.map f = D := by
      ext x; simp only [B, Submodule.mem_map, Submodule.mem_comap]
      refine ⟨fun ⟨γ, hγ, heq⟩ ↦ heq ▸ hγ, fun hxD ↦ ?_⟩
      have hx_range : x ∈ LinearMap.range f := hrange.symm ▸ hDC hxD
      rcases hx_range with ⟨γ, rfl⟩; exact ⟨γ, hxD, rfl⟩
    have hBdim : Module.finrank R B = r := by
      rw [(Submodule.equivMapOfInjective f hinj B).finrank_eq, hBD, hDr]
    have horth_dim : Module.finrank R (Φ.orthogonal B) = Module.finrank R (Fin k → P) - r := by
      rw [Φ.finrank_orthogonal (nondegenerate_piDotBilin k), hBdim]
    have hminB : IsOuterMinimalIn R (C.restrictScalars R) (B.map f) :=
      (isOuterMinimalIn_map_iff_orthogonal hCk hG B).mpr (hcut (Φ.orthogonal B) horth_dim)
    rwa [hBD, isOuterMinimalIn_iff] at hminB

/-- Specialization of `isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet` to `r ≤ k`. -/
theorem isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet_of_le (R : Type*) {P : Type*}
    [Field R] [Field P] [Algebra R P] [FiniteDimensional R P] {t k : ℕ}
    {C : Submodule P (Fin t → P)} (hCk : Module.finrank P C = k)
    {G : Matrix (Fin k) (Fin t) P} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) {r : ℕ}
    (hr : r ≤ k) :
    IsOuterMinimalCode R (C.restrictScalars R) r ↔
      IsCuttingBlockingSet R {v : Fin k → P | ∃ (b : P) (j : Fin t), b • G.col j = v} r :=
  isOuterMinimalCode_restrictScalars_iff_isCuttingBlockingSet R hCk hG
    (hr.trans (Nat.le_mul_of_pos_left k Module.finrank_pos))

end CuttingBlockingCharacterization

end OuterMinimal

/-! ### Poset-metric $r$-minimal codes -/

section PosetMinimal

private lemma lowerSet_length_and_rk (ι : Type*) [PartialOrder ι] [Fintype ι] :
    HasLatticeLength (LowerSet ι) (Fintype.card ι) ∧
      ∀ I : LowerSet ι, latticeRk I = (I : Set ι).ncard := by
  refine hasLatticeLength_and_latticeRk_of_strictMono
    (fun I J hIJ ↦ Set.ncard_lt_ncard (LowerSet.coe_ssubset_coe.mpr hIJ) (J : Set ι).toFinite)
    (fun I ↦ ?_) (fun I hIpos ↦ ?_) ⟨⊤, ?_⟩
  · calc (I : Set ι).ncard ≤ (Set.univ : Set ι).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = Fintype.card ι := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  · obtain ⟨m, hm⟩ := (I : Set ι).toFinite.exists_maximal
      (Set.nonempty_of_ncard_ne_zero (by omega))
    let J : LowerSet ι := ⟨(I : Set ι) \ {m},
      I.lower.erase fun b hb hmb ↦ le_antisymm (hm.2 hb hmb) hmb⟩
    have hJI : J < I := LowerSet.coe_ssubset_coe.mp
      ⟨Set.sdiff_subset, fun hsub ↦ (hsub hm.1).2 rfl⟩
    exact ⟨J, hJI, Set.ncard_sdiff_singleton_of_mem hm.1⟩
  · rw [LowerSet.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- For any finite poset `ι`, the lattice `LowerSet ι` of order ideals has length
`Fintype.card ι`. -/
theorem hasLatticeLength_lowerSet (ι : Type*) [PartialOrder ι] [Fintype ι] :
    HasLatticeLength (LowerSet ι) (Fintype.card ι) :=
  (lowerSet_length_and_rk ι).1

/-- In `LowerSet ι` over a finite poset `ι`, `latticeRk I` equals `(I : Set ι).ncard`. -/
@[simp]
theorem latticeRk_lowerSet {ι : Type*} [PartialOrder ι] [Finite ι] (I : LowerSet ι) :
    latticeRk I = (I : Set ι).ncard := by
  cases nonempty_fintype ι
  exact (lowerSet_length_and_rk ι).2 I

/-- Poset support `σ(α) = {i : ι | ∃ j : ι, α j ≠ 0 ∧ i ≤ j}` of a word `α : ι → R`. -/
def posetWordSupport {R ι : Type*} [Zero R] [PartialOrder ι] (α : ι → R) : LowerSet ι :=
  ⟨{i : ι | ∃ j : ι, α j ≠ 0 ∧ i ≤ j}, fun _ _ huv ⟨j, hj0, hvj⟩ ↦ ⟨j, hj0, huv.trans hvj⟩⟩

/-- Definitional expansion of `posetWordSupport`. -/
theorem posetWordSupport_def {R ι : Type*} [Zero R] [PartialOrder ι] (α : ι → R) :
    posetWordSupport α = LowerSet.mk {i : ι | ∃ j : ι, α j ≠ 0 ∧ i ≤ j}
      (fun _ _ huv ⟨j, hj0, hvj⟩ ↦ ⟨j, hj0, huv.trans hvj⟩) := by rfl

@[simp]
theorem coe_posetWordSupport {R ι : Type*} [Zero R] [PartialOrder ι] (α : ι → R) :
    (posetWordSupport α : Set ι) = {i : ι | ∃ j : ι, α j ≠ 0 ∧ i ≤ j} := by rfl

@[simp, grind =]
theorem mem_posetWordSupport_iff {R ι : Type*} [Zero R] [PartialOrder ι] {α : ι → R} {i : ι} :
    i ∈ posetWordSupport α ↔ ∃ j : ι, α j ≠ 0 ∧ i ≤ j := by rfl

/-- `posetWordSupport` is a sublinear support on `ι → R` over any division ring `R`. -/
theorem isSublinearSupport_posetWordSupport (R ι : Type*) [DivisionRing R] [PartialOrder ι] :
    IsSublinearSupport R (posetWordSupport (R := R) (ι := ι)) := by
  rw [isSublinearSupport_iff]
  refine ⟨by ext i; simp, fun α β ↦ ?_, fun c β ↦ ?_⟩
  · rw [← LowerSet.coe_subset_coe]
    intro i hi
    rw [SetLike.mem_coe, mem_posetWordSupport_iff] at hi
    rcases hi with ⟨j, hj, hij⟩
    rw [LowerSet.coe_sup, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe,
      mem_posetWordSupport_iff, mem_posetWordSupport_iff]
    by_cases hα : α j = 0
    · exact Or.inr ⟨j, fun hβ ↦ hj (by simp [hα, hβ]), hij⟩
    · exact Or.inl ⟨j, hα, hij⟩
  · rw [← LowerSet.coe_subset_coe]
    intro i hi
    rw [SetLike.mem_coe, mem_posetWordSupport_iff] at hi ⊢
    rcases hi with ⟨j, hj, hij⟩
    exact ⟨j, fun hβ ↦ hj (by simp [hβ]), hij⟩

/-- Membership in the poset support submodule `μ(I)`: `α ∈ μ(I) ↔ ∀ j ∉ I, α j = 0`. -/
theorem mem_supportSubmodule_posetWordSupport_iff {R ι : Type*} [DivisionRing R] [PartialOrder ι]
    (I : LowerSet ι) (α : ι → R) :
    α ∈ supportSubmodule R posetWordSupport (isSublinearSupport_posetWordSupport R ι) I ↔
      ∀ j : ι, j ∉ I → α j = 0 := by
  rw [mem_supportSubmodule_iff, ← LowerSet.coe_subset_coe]
  refine ⟨fun hsub j hjI ↦ ?_, fun hzero i hi ↦ ?_⟩
  · by_contra hαj
    exact hjI (hsub (mem_posetWordSupport_iff.mpr ⟨j, hαj, le_rfl⟩))
  · rw [SetLike.mem_coe, mem_posetWordSupport_iff] at hi
    rcases hi with ⟨j, hαj, hij⟩
    have hjI : j ∈ I := by by_contra hj_not; exact hαj (hzero j hj_not)
    exact I.lower hij hjI

/-- Over a division ring `R` and finite poset `ι`, `dim_R μ(I) = latticeRk I`. -/
theorem finrank_supportSubmodule_posetWordSupport (R : Type*) {ι : Type*} [DivisionRing R]
    [PartialOrder ι] [Finite ι] (I : LowerSet ι) :
    Module.finrank R (supportSubmodule R posetWordSupport
      (isSublinearSupport_posetWordSupport R ι) I) = latticeRk I := by
  classical
  cases nonempty_fintype ι
  rw [latticeRk_lowerSet]
  let e : supportSubmodule R posetWordSupport
      (isSublinearSupport_posetWordSupport R ι) I ≃ₗ[R] (↥(I : Set ι) → R) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun f ↦ ⟨fun j ↦ if hj : j ∈ (I : Set ι) then f ⟨j, hj⟩ else 0, by
        rw [mem_supportSubmodule_posetWordSupport_iff]; intro j hj
        have hj' : j ∉ (I : Set ι) := hj; simp [hj']⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by
        ext j; by_cases hj : j ∈ (I : Set ι)
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          exact ((mem_supportSubmodule_posetWordSupport_iff I x.1).mp x.2 j hj).symm
      right_inv := fun f ↦ by ext ⟨j, hj⟩; simp [hj] }
  rw [e.finrank_eq, Module.finrank_pi, Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Membership characterization for the poset set support `λ(A)`. -/
@[simp, grind =]
theorem mem_setSupport_posetWordSupport_iff {R ι : Type*} [Zero R] [PartialOrder ι] [Fintype ι]
    {A : Set (ι → R)} {i : ι} :
    i ∈ setSupport (hasLatticeLength_lowerSet ι) posetWordSupport A ↔
      ∃ α ∈ A, ∃ j : ι, α j ≠ 0 ∧ i ≤ j := by
  rw [setSupport_def, latticeSup_eq_sSup, LowerSet.mem_sSup_iff]
  simp only [Set.mem_image, exists_exists_and_eq_and, mem_posetWordSupport_iff]

/-- A subcode `D` is poset-minimal in `C` if `D` is `σ`-minimal in `C` for `posetWordSupport`. -/
def IsPosetMinimalIn {R ι : Type*} [Field R] [PartialOrder ι] [Fintype ι]
    (D C : Submodule R (ι → R)) : Prop :=
  IsSigmaMinimalSubcode (hasLatticeLength_lowerSet ι) posetWordSupport C D

/-- Definitional expansion of `IsPosetMinimalIn`. -/
theorem isPosetMinimalIn_def {R ι : Type*} [Field R] [PartialOrder ι] [Fintype ι]
    (D C : Submodule R (ι → R)) :
    IsPosetMinimalIn D C =
      IsSigmaMinimalSubcode (hasLatticeLength_lowerSet ι) posetWordSupport C D := by rfl

@[simp, grind =]
theorem isPosetMinimalIn_iff {R ι : Type*} [Field R] [PartialOrder ι] [Fintype ι]
    {D C : Submodule R (ι → R)} :
    IsPosetMinimalIn D C ↔
      IsSigmaMinimalSubcode (hasLatticeLength_lowerSet ι) posetWordSupport C D := by rfl

/-- A linear code `C : Submodule R (ι → R)` is `r`-minimal with respect to the poset `ι` if it is
`(posetWordSupport, r)`-minimal. -/
def IsPosetMinimalCode {R ι : Type*} [Field R] [PartialOrder ι] [Fintype ι]
    (C : Submodule R (ι → R)) (r : ℕ) : Prop :=
  IsSigmaMinimalCode (hasLatticeLength_lowerSet ι) posetWordSupport C r

/-- Definitional expansion of `IsPosetMinimalCode`. -/
theorem isPosetMinimalCode_def {R ι : Type*} [Field R] [PartialOrder ι] [Fintype ι]
    (C : Submodule R (ι → R)) (r : ℕ) :
    IsPosetMinimalCode C r =
      IsSigmaMinimalCode (hasLatticeLength_lowerSet ι) posetWordSupport C r := by rfl

@[simp, grind =]
theorem isPosetMinimalCode_iff_isSigmaMinimalCode {R ι : Type*} [Field R] [PartialOrder ι]
    [Fintype ι] {C : Submodule R (ι → R)} {r : ℕ} :
    IsPosetMinimalCode C r ↔
      IsSigmaMinimalCode (hasLatticeLength_lowerSet ι) posetWordSupport C r := by rfl

section DualColumnCharacterizations

variable {R ι : Type*} [Field R] [PartialOrder ι] [Fintype ι]

private lemma col_eq_zero_of_notMem_setSupport {k : ℕ} {C : Submodule R (ι → R)}
    {G : Matrix (Fin k) ι R} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) {i : ι}
    (hi : i ∉ setSupport (hasLatticeLength_lowerSet ι) posetWordSupport (C : Set (ι → R))) :
    G.col i = 0 := by
  ext s; by_contra hne; apply hi; rw [mem_setSupport_posetWordSupport_iff]
  refine ⟨G.row s, ?_, i, hne, le_rfl⟩
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  exact G.row_mem_generatedBy s

private lemma notMem_setSupport_map_vecMulLinear_iff {k : ℕ} {C : Submodule R (ι → R)}
    {G : Matrix (Fin k) ι R} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G)
    (B : Submodule R (Fin k → R)) (i : ι) :
    i ∉ setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
        ((B.map G.vecMulLinear : Submodule R (ι → R)) : Set (ι → R)) ↔
      ∀ j ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
        (C : Set (ι → R)) : LowerSet ι) : Set ι), i ≤ j → G.col j ∈ B.euclideanDual := by
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rw [← Matrix.generatedBy_def]; exact (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  refine ⟨fun hiD j _ hij ↦ Submodule.mem_euclideanDual.mpr fun γ hγB ↦ ?_, fun hall hiD ↦ ?_⟩
  · by_contra hdot; apply hiD; rw [mem_setSupport_posetWordSupport_iff]
    exact ⟨G.vecMulLinear γ, ⟨γ, hγB, rfl⟩, j, hdot, hij⟩
  · rw [mem_setSupport_posetWordSupport_iff] at hiD
    obtain ⟨_, ⟨γ, hγB, rfl⟩, j, hj_ne, hij⟩ := hiD
    have hjC : j ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
        (C : Set (ι → R)) : LowerSet ι) : Set ι) := by
      rw [SetLike.mem_coe, mem_setSupport_posetWordSupport_iff]
      exact ⟨G.vecMulLinear γ, hrange ▸ ⟨γ, rfl⟩, j, hj_ne, le_rfl⟩
    exact hj_ne (Submodule.mem_euclideanDual.mp (hall j hjC hij) γ hγB)

/-- Dual-column span characterization of poset-minimal subcodes: for a `k`-dimensional code
`C ≤ R^ι` with generator matrix `G : Matrix (Fin k) ι R` and `B ≤ R^k`, `D = B.map G.vecMulLinear`
is poset-minimal in `C` iff `B.euclideanDual` is spanned by the columns `G.col i` (`i ∈ λ(C)`)
such that `G.col j ∈ B.euclideanDual` for all `j ∈ λ(C)` with `i ≤ j`. -/
theorem isPosetMinimalIn_map_vecMulLinear_iff {k : ℕ} {C : Submodule R (ι → R)}
    (hCk : Module.finrank R C = k) {G : Matrix (Fin k) ι R}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (B : Submodule R (Fin k → R)) :
    IsPosetMinimalIn (B.map G.vecMulLinear) C ↔
      Submodule.span R {v : Fin k → R |
        ∃ i ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
          (C : Set (ι → R)) : LowerSet ι) : Set ι),
          (∀ j ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
            (C : Set (ι → R)) : LowerSet ι) : Set ι), i ≤ j → G.col j ∈ B.euclideanDual) ∧
            G.col i = v} = B.euclideanDual := by
  let suppC : LowerSet ι :=
    setSupport (hasLatticeLength_lowerSet ι) posetWordSupport (C : Set (ι → R))
  let D := B.map G.vecMulLinear
  let T : Set (Fin k → R) := {v : Fin k → R |
    ∃ i ∈ (suppC : Set ι),
      (∀ j ∈ (suppC : Set ι), i ≤ j → G.col j ∈ B.euclideanDual) ∧ G.col i = v}
  have hinj : Function.Injective G.vecMulLinear :=
    vecMulLinear_injective_of_isGeneratorMatrix hCk hG
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rw [← Matrix.generatedBy_def]; exact (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hDC : D ≤ C := hrange ▸ LinearMap.map_le_range
  rw [isPosetMinimalIn_iff,
    isSigmaMinimalSubcode_iff_inf_supportSubmodule_eq (hasLatticeLength_lowerSet ι)
      (isSublinearSupport_posetWordSupport R ι) (finrank_supportSubmodule_posetWordSupport R) hDC]
  have hmem_mu : ∀ γ : Fin k → R,
      G.vecMulLinear γ ∈ supportSubmodule R posetWordSupport
        (isSublinearSupport_posetWordSupport R ι)
        (setSupport (hasLatticeLength_lowerSet ι) posetWordSupport (D : Set (ι → R))) ↔
      γ ∈ (Submodule.span R T).euclideanDual := by
    intro γ
    rw [mem_supportSubmodule_posetWordSupport_iff, Submodule.mem_euclideanDual_span]
    refine ⟨?_, fun hγ i hiD ↦ ?_⟩
    · rintro hγ _ ⟨i, _, hi_cond, rfl⟩
      rw [dotProduct_comm]
      exact hγ i ((notMem_setSupport_map_vecMulLinear_iff hG B i).mpr hi_cond)
    · by_cases hiC : i ∈ (suppC : Set ι)
      · have h0 := hγ ⟨i, hiC, (notMem_setSupport_map_vecMulLinear_iff hG B i).mp hiD, rfl⟩
        rwa [dotProduct_comm] at h0
      · change γ ⬝ᵥ G.col i = 0
        rw [col_eq_zero_of_notMem_setSupport hG hiC, dotProduct_zero]
  have hinf_iff :
      C ⊓ supportSubmodule R posetWordSupport (isSublinearSupport_posetWordSupport R ι)
        (setSupport (hasLatticeLength_lowerSet ι) posetWordSupport (D : Set (ι → R))) = D ↔
      (Submodule.span R T).euclideanDual = B := by
    refine ⟨fun hinf ↦ ?_, fun hdual ↦ ?_⟩
    · ext γ; rw [← hmem_mu]
      refine ⟨fun hμ ↦ ?_, fun hγB ↦ ?_⟩
      · have hmemD : G.vecMulLinear γ ∈ D := hinf ▸ ⟨hrange ▸ ⟨γ, rfl⟩, hμ⟩
        rcases hmemD with ⟨γ', hγ', hγγ'⟩; exact hinj hγγ' ▸ hγ'
      · have hmemD : G.vecMulLinear γ ∈ D := ⟨γ, hγB, rfl⟩
        rw [← hinf] at hmemD; exact hmemD.2
    · refine le_antisymm ?_ (le_inf hDC (le_supportSubmodule_setSupport
        (hasLatticeLength_lowerSet ι) (isSublinearSupport_posetWordSupport R ι) D))
      rintro x ⟨hxC, hxμ⟩
      rw [← hrange] at hxC; rcases hxC with ⟨γ, rfl⟩
      have hxμ' : γ ∈ B := hdual ▸ (hmem_mu γ).mp hxμ
      exact ⟨γ, hxμ', rfl⟩
  rw [hinf_iff]
  exact ⟨fun h ↦ by
      simpa only [Submodule.euclideanDual_euclideanDual] using congrArg Submodule.euclideanDual h,
    fun h ↦ by
      simpa only [Submodule.euclideanDual_euclideanDual] using congrArg Submodule.euclideanDual h⟩

/-- Generator-matrix characterization of poset `r`-minimal codes: for `C ≤ R^ι` of dimension `k`
with generator matrix `G : Matrix (Fin k) ι R` and `r ≤ k`, `C` is poset `r`-minimal iff every
`(k - r)`-dimensional subspace `L ≤ R^k` is spanned by the columns `G.col i` (`i ∈ λ(C)`) whose
upper bounds `j ∈ λ(C)` (`i ≤ j`) all satisfy `G.col j ∈ L`. -/
theorem isPosetMinimalCode_iff {k : ℕ} {C : Submodule R (ι → R)} (hCk : Module.finrank R C = k)
    {G : Matrix (Fin k) ι R} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) {r : ℕ}
    (hr : r ≤ k) :
    IsPosetMinimalCode C r ↔
      ∀ L : Submodule R (Fin k → R), Module.finrank R L = k - r →
        Submodule.span R {v : Fin k → R |
          ∃ i ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
            (C : Set (ι → R)) : LowerSet ι) : Set ι),
            (∀ j ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
              (C : Set (ι → R)) : LowerSet ι) : Set ι), i ≤ j → G.col j ∈ L) ∧
              G.col i = v} = L := by
  have hinj : Function.Injective G.vecMulLinear :=
    vecMulLinear_injective_of_isGeneratorMatrix hCk hG
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rw [← Matrix.generatedBy_def]; exact (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [isPosetMinimalCode_iff_isSigmaMinimalCode, isSigmaMinimalCode_iff]
  refine ⟨fun hmin L hLdim ↦ ?_, fun hspan D hDC hDr ↦ ?_⟩
  · let B : Submodule R (Fin k → R) := L.euclideanDual
    have hBL : B.euclideanDual = L := Submodule.euclideanDual_euclideanDual L
    have hBdim : Module.finrank R B = r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual L
      rw [Fintype.card_fin, hLdim] at hsum; dsimp only [B]; omega
    have hmap_dim : Module.finrank R (B.map G.vecMulLinear) = r := by
      rw [← (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq, hBdim]
    have hminB : IsPosetMinimalIn (B.map G.vecMulLinear) C :=
      isPosetMinimalIn_iff.mpr (hmin _ (hrange ▸ LinearMap.map_le_range) hmap_dim)
    rwa [isPosetMinimalIn_map_vecMulLinear_iff hCk hG, hBL] at hminB
  · let B : Submodule R (Fin k → R) := D.comap G.vecMulLinear
    have hBD : B.map G.vecMulLinear = D := by
      ext x; simp only [B, Submodule.mem_map, Submodule.mem_comap]
      refine ⟨fun ⟨γ, hγ, heq⟩ ↦ heq ▸ hγ, fun hxD ↦ ?_⟩
      have hx_range : x ∈ LinearMap.range G.vecMulLinear := hrange.symm ▸ hDC hxD
      rcases hx_range with ⟨γ, rfl⟩; exact ⟨γ, hxD, rfl⟩
    have hBdim : Module.finrank R B = r := by
      rw [(Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq, hBD, hDr]
    have hdual_dim : Module.finrank R B.euclideanDual = k - r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual B
      rw [Fintype.card_fin, hBdim] at hsum; omega
    have hminB : IsPosetMinimalIn (B.map G.vecMulLinear) C :=
      (isPosetMinimalIn_map_vecMulLinear_iff hCk hG B).mpr (hspan B.euclideanDual hdual_dim)
    rwa [hBD, isPosetMinimalIn_iff] at hminB

/-- When the poset `ι` is an antichain (`∀ i j, i ≤ j → i = j`), a `k`-dimensional code `C ≤ R^ι`
with generator matrix `G` is poset `r`-minimal (for `r ≤ k`) iff `Set.range G.col` is a cutting
`r`-blocking set of `Fin k → R`. -/
theorem isPosetMinimalCode_iff_isCuttingBlockingSet_of_antichain
    (hantichain : ∀ i j : ι, i ≤ j → i = j) {k : ℕ} {C : Submodule R (ι → R)}
    (hCk : Module.finrank R C = k) {G : Matrix (Fin k) ι R}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) {r : ℕ} (hr : r ≤ k) :
    IsPosetMinimalCode C r ↔ IsCuttingBlockingSet R (Set.range G.col) r := by
  let suppC : LowerSet ι :=
    setSupport (hasLatticeLength_lowerSet ι) posetWordSupport (C : Set (ι → R))
  have hspan_eq : ∀ L : Submodule R (Fin k → R),
      Submodule.span R {v : Fin k → R |
        ∃ i ∈ (suppC : Set ι), (∀ j ∈ (suppC : Set ι), i ≤ j → G.col j ∈ L) ∧ G.col i = v} =
      Submodule.span R (Set.range G.col ∩ (L : Set (Fin k → R))) := fun L ↦ by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, hiC, hi_cond, rfl⟩; exact ⟨⟨i, rfl⟩, hi_cond i hiC le_rfl⟩
    · rintro v ⟨⟨i, rfl⟩, hiL⟩
      by_cases hiC : i ∈ (suppC : Set ι)
      · exact Submodule.subset_span ⟨i, hiC, fun j _ hij ↦ hantichain i j hij ▸ hiL, rfl⟩
      · rw [col_eq_zero_of_notMem_setSupport hG hiC]; exact Submodule.zero_mem _
  rw [isPosetMinimalCode_iff hCk hG hr, isCuttingBlockingSet_iff, Module.finrank_fin_fun]
  exact forall_congr' fun L ↦ imp_congr_right fun _ ↦ by rw [hspan_eq L]

end DualColumnCharacterizations

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

private lemma zmod2_fin2_nonzero_cases {w : Fin 2 → ZMod 2} (hw : w ≠ 0) :
    w = ![1, 0] ∨ w = ![0, 1] ∨ w = ![1, 1] := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h2 (w 0) with h0 | h0 <;> rcases h2 (w 1) with h1 | h1
  · exfalso; apply hw; ext i; fin_cases i <;> assumption
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> assumption))
  · exact Or.inl (by ext i; fin_cases i <;> assumption)
  · exact Or.inr (Or.inr (by ext i; fin_cases i <;> assumption))

private def simplexGenFin3 : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1

/-- On the chain poset `Fin 3` (`0 ≤ 1 ≤ 2`), the `[3, 2]` binary simplex code has columns forming
a cutting `1`-blocking set of `(ZMod 2)^2`, yet is not poset `1`-minimal, showing that the
antichain hypothesis in `isPosetMinimalCode_iff_isCuttingBlockingSet_of_antichain` is sharp. -/
theorem not_isPosetMinimalCode_simplex_fin_three :
    ∃ (C : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (G : Matrix (Fin 2) (Fin 3) (ZMod 2)),
      Module.finrank (ZMod 2) C = 2 ∧ TauCeti.LinearCode.IsGeneratorMatrix C G ∧
        IsCuttingBlockingSet (ZMod 2) (Set.range G.col) 1 ∧ ¬ IsPosetMinimalCode C 1 := by
  let G := simplexGenFin3; let C := G.generatedBy
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrFun hg 0; have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, G,
      simplexGenFin3, Matrix.row_apply, Matrix.of_apply] at h0 h1
    fin_cases i; exacts [by simpa using h0, by simpa using h1]
  have hCk : Module.finrank (ZMod 2) C = 2 :=
    (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      G.isGeneratorMatrix_generatedBy hli).symm.trans (Fintype.card_fin 2)
  refine ⟨C, G, hCk, G.isGeneratorMatrix_generatedBy, ?_, ?_⟩
  · rw [isCuttingBlockingSet_iff, Module.finrank_fin_fun]; intro V hVdim
    obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.mp hVdim
    have hv_mem : (v : Fin 2 → ZMod 2) ∈ Set.range G.col := by
      rcases zmod2_fin2_nonzero_cases (fun hz ↦ hv0 (Subtype.ext hz)) with h | h | h
      · exact ⟨0, by ext i; fin_cases i <;> simp [h, G, simplexGenFin3]⟩
      · exact ⟨1, by ext i; fin_cases i <;> simp [h, G, simplexGenFin3]⟩
      · exact ⟨2, by ext i; fin_cases i <;> simp [h, G, simplexGenFin3]⟩
    refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_right) fun x hx ↦ ?_
    obtain ⟨c, hc⟩ := hvspan ⟨x, hx⟩
    have hcx : x = c • v.1 := by simpa using (congrArg Subtype.val hc).symm
    rw [hcx]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨hv_mem, v.2⟩)
  · rw [isPosetMinimalCode_iff hCk G.isGeneratorMatrix_generatedBy (by decide)]; intro hall
    let L : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {![1, 0]}
    have h10_ne : (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by
      have := congrFun h 0; simp at this
    have hspan := hall L (finrank_span_singleton h10_ne)
    have h2_mem : (2 : Fin 3) ∈ ((setSupport (hasLatticeLength_lowerSet (Fin 3)) posetWordSupport
        (C : Set (Fin 3 → ZMod 2)) : LowerSet (Fin 3)) : Set (Fin 3)) := by
      rw [SetLike.mem_coe, mem_setSupport_posetWordSupport_iff]
      exact ⟨G.row 0, G.row_mem_generatedBy 0, 2, by simp [G, simplexGenFin3], le_rfl⟩
    have hcol2 : G.col 2 ∉ L := fun hmem ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc1 := congrFun hc 1; simp [G, simplexGenFin3] at hc1
    have hemp : {v : Fin 2 → ZMod 2 |
        ∃ i ∈ ((setSupport (hasLatticeLength_lowerSet (Fin 3)) posetWordSupport
          (C : Set (Fin 3 → ZMod 2)) : LowerSet (Fin 3)) : Set (Fin 3)),
          (∀ j ∈ ((setSupport (hasLatticeLength_lowerSet (Fin 3)) posetWordSupport
            (C : Set (Fin 3 → ZMod 2)) : LowerSet (Fin 3)) : Set (Fin 3)), i ≤ j → G.col j ∈ L) ∧
            G.col i = v} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨i, _, hi_cond, _⟩ ↦
        hcol2 (hi_cond 2 h2_mem (Fin.le_last i))
    rw [hemp, Submodule.span_empty] at hspan
    have hmemL : (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ∈ L := Submodule.subset_span rfl
    rw [← hspan, Submodule.mem_bot] at hmemL; exact h10_ne hmemL

private def cubePosetGen : Matrix (Fin 2) (Fin 2 × Fin 2 × Fin 2) (ZMod 2) :=
  Matrix.of fun r p ↦
    if p = (0, 0, 0) ∨ p = (0, 0, 1) then ![1, 0] r
    else if p = (0, 1, 0) then ![0, 1] r
    else if p = (1, 0, 0) then ![1, 1] r else 0

/-- There exists a `2`-dimensional binary code `C` on the non-antichain cube poset
`Fin 2 × Fin 2 × Fin 2` whose poset support `λ(C)` is itself not an antichain and which is poset
`1`-minimal. -/
theorem exists_nonAntichain_isPosetMinimalCode :
    ∃ (C : Submodule (ZMod 2) ((Fin 2 × Fin 2 × Fin 2) → ZMod 2)),
      (∃ u v : Fin 2 × Fin 2 × Fin 2,
        u ∈ setSupport (hasLatticeLength_lowerSet (Fin 2 × Fin 2 × Fin 2))
          posetWordSupport (C : Set ((Fin 2 × Fin 2 × Fin 2) → ZMod 2)) ∧
        v ∈ setSupport (hasLatticeLength_lowerSet (Fin 2 × Fin 2 × Fin 2))
          posetWordSupport (C : Set ((Fin 2 × Fin 2 × Fin 2) → ZMod 2)) ∧ u < v) ∧
      Module.finrank (ZMod 2) C = 2 ∧ IsPosetMinimalCode C 1 := by
  let ι := Fin 2 × Fin 2 × Fin 2; let G := cubePosetGen; let C := G.generatedBy
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrFun hg (0, 0, 1); have h1 := congrFun hg (0, 1, 0)
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, G,
      cubePosetGen, Matrix.row_apply, Matrix.of_apply] at h0 h1
    fin_cases i; exacts [by simpa using h0, by simpa using h1]
  have hCk : Module.finrank (ZMod 2) C = 2 :=
    (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      G.isGeneratorMatrix_generatedBy hli).symm.trans (Fintype.card_fin 2)
  have hmem_of : ∀ (r : Fin 2) (p : ι), G r p ≠ 0 →
      p ∈ setSupport (hasLatticeLength_lowerSet ι) posetWordSupport (C : Set (ι → ZMod 2)) :=
    fun r p hp ↦ mem_setSupport_posetWordSupport_iff.mpr
      ⟨G.row r, G.row_mem_generatedBy r, p, hp, le_rfl⟩
  have h000 := hmem_of 0 (0, 0, 0) (by simp [G, cubePosetGen])
  have h001 := hmem_of 0 (0, 0, 1) (by simp [G, cubePosetGen])
  have h010 := hmem_of 1 (0, 1, 0) (by simp [G, cubePosetGen])
  have h100 := hmem_of 0 (1, 0, 0) (by simp [G, cubePosetGen])
  have hsupp_sub : ∀ p : ι,
      p ∈ setSupport (hasLatticeLength_lowerSet ι) posetWordSupport (C : Set (ι → ZMod 2)) →
      p = (0, 0, 0) ∨ p = (0, 0, 1) ∨ p = (0, 1, 0) ∨ p = (1, 0, 0) := by
    intro p hp; obtain ⟨α, hαC, q, hαq, hpq⟩ := mem_setSupport_posetWordSupport_iff.mp hp
    have hq_cases : q = (0, 0, 0) ∨ q = (0, 0, 1) ∨ q = (0, 1, 0) ∨ q = (1, 0, 0) := by
      by_contra hnot; rcases Matrix.mem_generatedBy_iff.mp hαC with ⟨γ, rfl⟩; apply hαq
      have hcol0 : G.col q = 0 := by
        ext r
        rcases not_or.mp hnot with ⟨h1, h234⟩
        rcases not_or.mp h234 with ⟨h2, h34⟩
        rcases not_or.mp h34 with ⟨h3, h4⟩
        simp [G, cubePosetGen, h1, h2, h3, h4]
      change γ ⬝ᵥ G.col q = 0; rw [hcol0, dotProduct_zero]
    rcases p with ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; rcases hq_cases with rfl | rfl | rfl | rfl <;> revert hpq <;> decide
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exfalso; rcases hq_cases with rfl | rfl | rfl | rfl <;> revert hpq <;> decide
    · exfalso; rcases hq_cases with rfl | rfl | rfl | rfl <;> revert hpq <;> decide
    · exfalso; rcases hq_cases with rfl | rfl | rfl | rfl <;> revert hpq <;> decide
  refine ⟨C, ⟨(0, 0, 0), (0, 0, 1), h000, h001, lt_of_le_of_ne (by decide) (by decide)⟩, hCk, ?_⟩
  rw [isPosetMinimalCode_iff hCk G.isGeneratorMatrix_generatedBy (by decide)]; intro L hLdim
  obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.mp hLdim
  have hv_in : (v : Fin 2 → ZMod 2) ∈ {w : Fin 2 → ZMod 2 |
      ∃ i ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
        (C : Set (ι → ZMod 2)) : LowerSet ι) : Set ι),
        (∀ j ∈ ((setSupport (hasLatticeLength_lowerSet ι) posetWordSupport
          (C : Set (ι → ZMod 2)) : LowerSet ι) : Set ι), i ≤ j → G.col j ∈ L) ∧ G.col i = w} := by
    rcases zmod2_fin2_nonzero_cases (fun hz ↦ hv0 (Subtype.ext hz)) with h | h | h
    · have hcol : G.col (0, 0, 1) = v.1 := by ext r; fin_cases r <;> simp [h, G, cubePosetGen]
      refine ⟨(0, 0, 1), h001, fun j hjC hij ↦ ?_, hcol⟩
      have hj : j = (0, 0, 1) := by
        rcases hsupp_sub j hjC with rfl | rfl | rfl | rfl <;> revert hij <;> decide
      subst hj; exact hcol ▸ v.2
    · have hcol : G.col (0, 1, 0) = v.1 := by ext r; fin_cases r <;> simp [h, G, cubePosetGen]
      refine ⟨(0, 1, 0), h010, fun j hjC hij ↦ ?_, hcol⟩
      have hj : j = (0, 1, 0) := by
        rcases hsupp_sub j hjC with rfl | rfl | rfl | rfl <;> revert hij <;> decide
      subst hj; exact hcol ▸ v.2
    · have hcol : G.col (1, 0, 0) = v.1 := by ext r; fin_cases r <;> simp [h, G, cubePosetGen]
      refine ⟨(1, 0, 0), h100, fun j hjC hij ↦ ?_, hcol⟩
      have hj : j = (1, 0, 0) := by
        rcases hsupp_sub j hjC with rfl | rfl | rfl | rfl <;> revert hij <;> decide
      subst hj; exact hcol ▸ v.2
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hiC, hi_cond, heq⟩ ↦
      heq ▸ hi_cond i hiC le_rfl) fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := hvspan ⟨x, hx⟩
  have hcx : x = c • v.1 := by simpa using (congrArg Subtype.val hc).symm
  rw [hcx]
  exact Submodule.smul_mem _ c (Submodule.subset_span hv_in)

end Witnesses

end PosetMinimal

end LatticeSupport

end Papers.arxiv_2408_15592
