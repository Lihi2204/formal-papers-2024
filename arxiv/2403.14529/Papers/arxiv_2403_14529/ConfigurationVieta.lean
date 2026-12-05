module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import PaperLib.Topology.Constructions.Sym.Configuration
public import Papers.arxiv_2403_14529.ConfigurationCounterexamples
public import Papers.arxiv_2403_14529.ConfigurationSemialgebraic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Manifold
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

/-!
# Section 3 (Part 6D): Vieta Semialgebraicity, Configuration Submanifolds, and Refutations

Formalization of the Vieta-coordinate semialgebraicity, dimension $n + 4$, canonical embedded
submanifold structure on `Sym ℂ (n + 1)`, `Sym.configSet ℂ (n + 1)`, and
`UnorderedConfigurationSpace ℂ (Fin (n + 1))`, and Vieta real-algebraic refutations in Section 3
of Marko Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, lines 492–513):
* **Vieta semialgebraicity and dimension (`main.tex:496–497`, repaired)**:
  `nonConvexVietaSet`, `nonConvexVietaRealSet`, `isSemialgebraic_nonConvexVietaRealSet`,
  `semialgebraicDim_nonConvexVietaRealSet`.
* **Canonical embedded submanifolds and local closedness (`main.tex:496–497`, repaired)**:
  `isEmbeddedSubmanifold_nonConvexVietaSet`, `isLocallyClosed_nonConvexVietaSet`,
  `isEmbeddedSubmanifold_nonConvexVietaRealSet`, `isLocallyClosed_nonConvexVietaRealSet`,
  `isEmbeddedSubmanifold_nonConvexSymSet`, `isLocallyClosed_nonConvexSymSet`,
  `isEmbeddedSubmanifold_nonConvexConfigSet`, `isLocallyClosed_nonConvexConfigSet`,
  `nonConvexUnorderedConfig`, `nonempty_nonConvexUnorderedConfig`,
  `isEmbeddedSubmanifold_nonConvexUnorderedConfig`, and
  `isLocallyClosed_nonConvexUnorderedConfig`.
* **Vieta real-algebraic refutations (`main.tex:496–497`, $n = 2, 3$)**:
  `vietaUnorderedConfigMap`, `not_isAlgebraicSet_vieta_nonConvexConfigSet_{two,three}`,
  `not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_{two,three}`, preimage/trace refutations,
  and universal refutation theorems `refute_realAlgebraic_nonConvex{ConfigSet,UnorderedConfig}`,
  `refute_trace_isAlgebraicSet_nonConvex{ConfigSet,UnorderedConfig}`.

## Source correspondence

In `main.tex` (Section 3, `arXiv:2403.14529v1`):
* Semialgebraicity and dimension in Vieta coordinates (`main.tex:496–497`, repaired):
  `Papers.arxiv_2403_14529.nonConvexVietaSet`,
  `Papers.arxiv_2403_14529.nonConvexVietaRealSet`,
  `Papers.arxiv_2403_14529.isSemialgebraic_nonConvexVietaRealSet`,
  `Papers.arxiv_2403_14529.semialgebraicDim_nonConvexVietaRealSet`.
* Configuration-space embedded submanifolds and local closedness (`main.tex:496–497`, repaired):
  `Papers.arxiv_2403_14529.isEmbeddedSubmanifold_nonConvexSymSet`,
  `Papers.arxiv_2403_14529.isLocallyClosed_nonConvexSymSet`,
  `Papers.arxiv_2403_14529.isEmbeddedSubmanifold_nonConvexConfigSet`,
  `Papers.arxiv_2403_14529.isLocallyClosed_nonConvexConfigSet`,
  `Papers.arxiv_2403_14529.nonConvexUnorderedConfig`,
  `Papers.arxiv_2403_14529.isEmbeddedSubmanifold_nonConvexUnorderedConfig`,
  `Papers.arxiv_2403_14529.isLocallyClosed_nonConvexUnorderedConfig`.
* Vieta real-algebraic refutations (`main.tex:496–497`):
  `Papers.arxiv_2403_14529.vietaUnorderedConfigMap`,
  `Papers.arxiv_2403_14529.not_isAlgebraicSet_vieta_nonConvexConfigSet_two`,
  `Papers.arxiv_2403_14529.not_isAlgebraicSet_vieta_nonConvexConfigSet_three`,
  `Papers.arxiv_2403_14529.not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_two`,
  `Papers.arxiv_2403_14529.not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_three`,
  `Papers.arxiv_2403_14529.refute_realAlgebraic_nonConvexConfigSet`,
  `Papers.arxiv_2403_14529.refute_realAlgebraic_nonConvexUnorderedConfig`.

## Formalization Notes

In `arXiv:2403.14529v1`, the proposition at `main.tex:496–497` states without qualification that
the non-$n$-convex locus in $C_{n+1}$ (resp. $\mathrm{UConf}_{n+1}(\mathbb{C})$) is a real
algebraic subset (resp. closed/real algebraic submanifold). This module proves the repaired
semialgebraicity of dimension $n + 4$, local closedness, and embedded $C^\infty$ submanifold
structure alongside the Vieta real-algebraic refutations for `Sym.configSet` and
`UnorderedConfigurationSpace`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Manifold PaperLib Set Topology
open scoped Manifold Polynomial Real

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 3.10E (cont.): Vieta Semialgebraicity, Submanifolds, and Dimension $n + 4$ -/

section VietaSemialgebraic

private noncomputable def cMulV {V : Type*} (a b : MvPolynomial V ℝ × MvPolynomial V ℝ) :
    MvPolynomial V ℝ × MvPolynomial V ℝ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private noncomputable def evalPairV {V : Type*} (y : V → ℝ)
    (p : MvPolynomial V ℝ × MvPolynomial V ℝ) : ℂ :=
  ⟨MvPolynomial.eval y p.1, MvPolynomial.eval y p.2⟩

private lemma evalPairV_cMulV {V : Type*} (y : V → ℝ)
    (a b : MvPolynomial V ℝ × MvPolynomial V ℝ) :
    evalPairV y (cMulV a b) = evalPairV y a * evalPairV y b := by
  apply Complex.ext <;> simp [evalPairV, cMulV]

private def iterOption : ℕ → Type → Type
  | 0, α => α
  | k + 1, α => Option (iterOption k α)

private def liftBase (α : Type) : (k : ℕ) → α → iterOption k α
  | 0, a => a
  | k + 1, a => some (liftBase α k a)

private def liftVar (α : Type) : {k : ℕ} → Fin k → iterOption k α
  | 0, i => Fin.elim0 i
  | _ + 1, i =>
    if h : i.1 = 0 then none
    else some (liftVar α ⟨i.1 - 1, by omega⟩)

private lemma liftBase_injective (α : Type) :
    ∀ k : ℕ, Function.Injective (liftBase α k)
  | 0, _, _, h => h
  | k + 1, _, _, h => liftBase_injective α k (Option.some.inj h)

private lemma liftVar_injective (α : Type) :
    ∀ {k : ℕ}, Function.Injective (liftVar α (k := k))
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, i, j, h => by
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact Fin.ext (by omega)
    · simp [liftVar, hi, hj] at h
    · simp [liftVar, hi, hj] at h
    · simp only [liftVar, hi, hj, ↓reduceDIte] at h
      have hsub := liftVar_injective α (Option.some.inj h)
      have hval := congrArg Fin.val hsub
      exact Fin.ext (by dsimp at hval; omega)

private lemma liftBase_ne_liftVar (α : Type) :
    ∀ (k : ℕ) (a : α) (i : Fin k), liftBase α k a ≠ liftVar α i
  | 0, _, i => Fin.elim0 i
  | k + 1, a, i => by
    by_cases hi : i.1 = 0
    · simp only [liftBase, liftVar, hi, ↓reduceDIte]
      exact Option.some_ne_none _
    · simp only [liftBase, liftVar, hi, ↓reduceDIte]
      intro h
      exact liftBase_ne_liftVar α k a ⟨i.1 - 1, by omega⟩ (Option.some.inj h)

private lemma isSemialgebraic_image_iterOption (α : Type) :
    ∀ (k : ℕ) (S : Set (iterOption k α → ℝ)),
      TauCeti.IsSemialgebraic S →
      TauCeti.IsSemialgebraic
        ((fun z : iterOption k α → ℝ ↦ fun a ↦ z (liftBase α k a)) '' S)
  | 0, S, hS => by
    have heq : (fun z : iterOption 0 α → ℝ ↦ fun a ↦ z (liftBase α 0 a)) '' S = S :=
      Set.image_id' S
    rwa [heq]
  | k + 1, S, hS => by
    have heq : (fun z : iterOption (k + 1) α → ℝ ↦ fun a ↦ z (liftBase α (k + 1) a)) '' S =
        (fun y : iterOption k α → ℝ ↦ fun a ↦ y (liftBase α k a)) ''
          ((fun z : iterOption (k + 1) α → ℝ ↦ z ∘ some) '' S) := by
      rw [Set.image_image]; rfl
    rw [heq]
    exact isSemialgebraic_image_iterOption α k _ hS.image_comp_some

private lemma isSemialgebraic_image_eval {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) (f : Fin m → MvPolynomial (Fin m) ℝ) :
    TauCeti.IsSemialgebraic
      ((fun x : Fin m → ℝ ↦ fun j : Fin m ↦ MvPolynomial.eval x (f j)) '' S) := by
  classical
  let lv : Fin m → iterOption m (Fin m) := liftVar (Fin m)
  let lb : Fin m → iterOption m (Fin m) := liftBase (Fin m) m
  let U : Set (iterOption m (Fin m) → ℝ) :=
    ((fun z : iterOption m (Fin m) → ℝ ↦ z ∘ lv) ⁻¹' S) ∩
      ⋂ j : Fin m, {z | MvPolynomial.eval z (MvPolynomial.X (lb j)) =
        MvPolynomial.eval z (MvPolynomial.rename lv (f j))}
  have hU : TauCeti.IsSemialgebraic U :=
    (hS.preimage_comp lv).inter
      (TauCeti.IsSemialgebraic.iInter fun j ↦ TauCeti.isSemialgebraic_eval_eq _ _)
  have him : (fun z : iterOption m (Fin m) → ℝ ↦ fun a ↦ z (lb a)) '' U =
      (fun x : Fin m → ℝ ↦ fun j : Fin m ↦ MvPolynomial.eval x (f j)) '' S := by
    ext y
    simp only [Set.mem_image, U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_ofPred_eq, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    constructor
    · rintro ⟨z, ⟨hzS, hzeq⟩, rfl⟩
      refine ⟨z ∘ lv, hzS, funext fun j ↦ (hzeq j).symm⟩
    · rintro ⟨x, hxS, rfl⟩
      let z : iterOption m (Fin m) → ℝ := fun u ↦
        if h : ∃ i : Fin m, lv i = u then x h.choose
        else if h' : ∃ j : Fin m, lb j = u then MvPolynomial.eval x (f h'.choose)
        else 0
      have hz_var : z ∘ lv = x := funext fun i ↦ by
        have h : ∃ i' : Fin m, lv i' = lv i := ⟨i, rfl⟩
        simp only [Function.comp_apply, z, h, ↓reduceDIte]
        rw [liftVar_injective (Fin m) h.choose_spec]
      have hz_base : ∀ j : Fin m, z (lb j) = MvPolynomial.eval x (f j) := fun j ↦ by
        have h1 : ¬ ∃ i : Fin m, lv i = lb j := by
          rintro ⟨i, hi⟩
          exact liftBase_ne_liftVar (Fin m) m j i hi.symm
        have h2 : ∃ j' : Fin m, lb j' = lb j := ⟨j, rfl⟩
        simp only [z, h1, ↓reduceDIte, h2]
        rw [liftBase_injective (Fin m) m h2.choose_spec]
      refine ⟨z, ⟨?_, fun j ↦ ?_⟩, funext hz_base⟩
      · rwa [hz_var]
      · rw [hz_base j, hz_var]
  rw [← him]
  exact isSemialgebraic_image_iterOption (Fin m) m U hU

private noncomputable def prodCoeffPair (n : ℕ) :
    List (Fin (n + 1)) → ℕ →
      MvPolynomial (Fin (2 * (n + 1))) ℝ × MvPolynomial (Fin (2 * (n + 1))) ℝ
  | [], m => if m = 0 then (1, 0) else (0, 0)
  | a :: t, 0 =>
    let q := prodCoeffPair n t 0
    let za : MvPolynomial (Fin (2 * (n + 1))) ℝ × MvPolynomial (Fin (2 * (n + 1))) ℝ :=
      (MvPolynomial.X ⟨a.1, by omega⟩, MvPolynomial.X ⟨(n + 1) + a.1, by omega⟩)
    let p := cMulV za q
    (-p.1, -p.2)
  | a :: t, m + 1 =>
    let q1 := prodCoeffPair n t m
    let q2 := prodCoeffPair n t (m + 1)
    let za : MvPolynomial (Fin (2 * (n + 1))) ℝ × MvPolynomial (Fin (2 * (n + 1))) ℝ :=
      (MvPolynomial.X ⟨a.1, by omega⟩, MvPolynomial.X ⟨(n + 1) + a.1, by omega⟩)
    let p := cMulV za q2
    (q1.1 - p.1, q1.2 - p.2)

private lemma evalPairV_prodCoeffPair (n : ℕ) (x : Fin (2 * (n + 1)) → ℝ)
    (l : List (Fin (n + 1))) (m : ℕ) :
    evalPairV x (prodCoeffPair n l m) =
      ((l.map fun i ↦ Polynomial.X -
        Polynomial.C ((complexToRealEquiv (n + 1)).symm x i)).prod).coeff m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | zero => apply Complex.ext <;> simp [prodCoeffPair, evalPairV]
    | succ m => apply Complex.ext <;> simp [prodCoeffPair, evalPairV, Polynomial.coeff_one]
  | cons a t ih =>
    have hneg : ∀ p : MvPolynomial (Fin (2 * (n + 1))) ℝ × MvPolynomial (Fin (2 * (n + 1))) ℝ,
        evalPairV x (-p.1, -p.2) = -evalPairV x p := fun p ↦
      Complex.ext (by simp [evalPairV]) (by simp [evalPairV])
    have hsub : ∀ p q : MvPolynomial (Fin (2 * (n + 1))) ℝ × MvPolynomial (Fin (2 * (n + 1))) ℝ,
        evalPairV x (p.1 - q.1, p.2 - q.2) = evalPairV x p - evalPairV x q := fun p q ↦
      Complex.ext (by simp [evalPairV]) (by simp [evalPairV])
    have hza : evalPairV x (MvPolynomial.X ⟨a.1, by omega⟩,
        MvPolynomial.X ⟨(n + 1) + a.1, by omega⟩) =
        (complexToRealEquiv (n + 1)).symm x a :=
      Complex.ext (by simp [evalPairV]) (by simp [evalPairV])
    rw [List.map_cons, List.prod_cons]
    cases m with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
        Polynomial.coeff_C_mul]
      dsimp only [prodCoeffPair]
      rw [hneg, evalPairV_cMulV, hza, ih 0]
    | succ m =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      dsimp only [prodCoeffPair]
      rw [hsub, evalPairV_cMulV, hza, ih m, ih (m + 1)]

end VietaSemialgebraic

/-- The non-$n$-polynomially convex locus in Vieta complex coordinates $\mathbb{C}^{n+1}$
(`main.tex:494–497`). -/
@[expose] noncomputable def nonConvexVietaSet (n : ℕ) : Set (Fin (n + 1) → ℂ) :=
  symHomeomorphFin n '' nonConvexSymSet n

theorem nonConvexVietaSet_def (n : ℕ) :
    nonConvexVietaSet n = symHomeomorphFin n '' nonConvexSymSet n :=
  rfl

theorem nonConvexVietaSet_eq_image_vietaMap (n : ℕ) :
    nonConvexVietaSet n = vietaMap n '' nonConvexOrderedSet n := by
  ext w
  simp only [nonConvexVietaSet_def, Set.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc_cfg : c ∈ Sym.configSet ℂ (n + 1) := nonConvexSymSet_subset_configSet n hc
    obtain ⟨p, hp⟩ := Sym.configOfFn_surjective ⟨c, hc_cfg⟩
    have hpc : (Sym.configOfFn p : Sym ℂ (n + 1)) = c := congrArg Subtype.val hp
    refine ⟨p.1, ?_, ?_⟩
    · have hp_mem : Sym.configOfFn p ∈ nonConvexConfigSet n := by
        rwa [mem_nonConvexConfigSet_iff, hpc]
      exact (mem_nonConvexConfigSet_iff_configOfFn p).mp hp_mem
    · rw [vietaMap_eq_symHomeomorphFin_configOfFn, hpc]
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨Sym.ofFn Z, ?_, rfl⟩
    rw [mem_nonConvexSymSet_iff, symSupport_ofFn]
    exact hZ.2

/-- The non-$n$-polynomially convex locus in real Vieta coordinates $\mathbb{R}^{2(n+1)}$
(`main.tex:494–497`). -/
@[expose] noncomputable def nonConvexVietaRealSet (n : ℕ) : Set (Fin (2 * (n + 1)) → ℝ) :=
  complexToRealEquiv (n + 1) '' nonConvexVietaSet n

theorem nonConvexVietaRealSet_def (n : ℕ) :
    nonConvexVietaRealSet n = complexToRealEquiv (n + 1) '' nonConvexVietaSet n :=
  rfl

/-- **Semialgebraicity in Vieta coordinates (`main.tex:496–497`, repaired)**: in real Vieta
coordinates $\mathbb{R}^{2(n+1)}$, `nonConvexVietaRealSet n` is a semialgebraic subset. -/
theorem isSemialgebraic_nonConvexVietaRealSet (n : ℕ) :
    TauCeti.IsSemialgebraic (nonConvexVietaRealSet n) := by
  let A := complexToRealEquiv (n + 1)
  let f : Fin (2 * (n + 1)) → MvPolynomial (Fin (2 * (n + 1))) ℝ := fun j ↦
    if h : (j : ℕ) < n + 1 then (prodCoeffPair n (List.finRange (n + 1)) j.1).1
    else (prodCoeffPair n (List.finRange (n + 1)) (j.1 - (n + 1))).2
  have heval_eq : ∀ x : Fin (2 * (n + 1)) → ℝ,
      A (vietaMap n (A.symm x)) = fun j ↦ MvPolynomial.eval x (f j) := fun x ↦ by
    ext j
    have hprod_eq : ((List.finRange (n + 1)).map fun i ↦
          Polynomial.X - Polynomial.C (A.symm x i)).prod =
        ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (A.symm x i)) := by
      rw [← List.prod_toFinset (fun i : Fin (n + 1) ↦
        Polynomial.X - Polynomial.C (A.symm x i)) (List.nodup_finRange (n + 1)),
        List.toFinset_finRange]
    rw [complexToRealEquiv_apply]
    by_cases hj : (j : ℕ) < n + 1
    · simp only [hj, ↓reduceDIte, f]
      have hev := congrArg Complex.re (evalPairV_prodCoeffPair n x (List.finRange (n + 1)) j.1)
      rw [hprod_eq] at hev
      simpa [evalPairV, vietaMap_apply] using hev.symm
    · simp only [hj, ↓reduceDIte, f]
      have hev := congrArg Complex.im
        (evalPairV_prodCoeffPair n x (List.finRange (n + 1)) (j.1 - (n + 1)))
      rw [hprod_eq] at hev
      simpa [evalPairV, vietaMap_apply] using hev.symm
  have him_eq : nonConvexVietaRealSet n =
      (fun x : Fin (2 * (n + 1)) → ℝ ↦ fun j ↦ MvPolynomial.eval x (f j)) ''
        nonConvexOrderedRealSet n := by
    rw [nonConvexVietaRealSet_def, nonConvexVietaSet_eq_image_vietaMap, nonConvexOrderedRealSet_def,
      Set.image_image, Set.image_image]
    refine Set.image_congr fun Z _ ↦ ?_
    have h := heval_eq (A Z)
    rwa [A.symm_apply_apply] at h
  rw [him_eq]
  exact isSemialgebraic_image_eval (isSemialgebraic_nonConvexOrderedRealSet n) f

/-- **Embedded submanifold structure in Vieta complex coordinates (`main.tex:496–497`, repaired)**:
for every $n > 1$, `nonConvexVietaSet n` is an $(n + 4)$-dimensional $C^\infty$ embedded
submanifold of $\mathbb{C}^{n+1}$. -/
theorem isEmbeddedSubmanifold_nonConvexVietaSet {n : ℕ} (hn : 1 < n) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ (n + 4) (nonConvexVietaSet n) := by
  let E := Fin (n + 1) → ℂ
  have hfin_E : Module.finrank ℝ E = 2 * (n + 1) := by
    rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
  have hd_le : n + 4 ≤ Module.finrank ℝ E := by omega
  refine (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mpr ⟨hd_le, fun w₀ hw₀ ↦ ?_⟩
  rw [nonConvexVietaSet_eq_image_vietaMap] at hw₀
  obtain ⟨Z₀, hZ₀, rfl⟩ := hw₀
  have hZ₀_ord : Z₀ ∈ Sym.orderedConfigSet ℂ (n + 1) := Sym.mem_orderedConfigSet.mpr hZ₀.1
  obtain ⟨e, he⟩ := isInvertible_fderiv_vietaMap hZ₀_ord
  obtain ⟨Θ, hΘ_fun, hZ₀_src, hΘ_sub, hΘ_symm_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph (contDiff_vietaMap n).contDiffOn
      isOpen_univ (Set.mem_univ Z₀) (by simp) he
  obtain ⟨ψ, hZ₀_ψ, hψ_slice, hψ_cd, hψ_symm_cd⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp
      (isEmbeddedSubmanifold_nonConvexOrderedSet hn)).2 Z₀ hZ₀
  let φ := Θ.symm.trans ψ
  have hw₀_src : vietaMap n Z₀ ∈ φ.source := by
    refine ⟨?_, ?_⟩
    · change vietaMap n Z₀ ∈ Θ.target
      rw [← hΘ_fun]
      exact Θ.map_source hZ₀_src
    · have hleft : Θ.symm (vietaMap n Z₀) = Z₀ := by
        rw [← hΘ_fun]
        exact Θ.left_inv hZ₀_src
      change Θ.symm (vietaMap n Z₀) ∈ ψ.source
      rwa [hleft]
  refine ⟨φ, hw₀_src, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun w hw ↦ ?_
    have hw1 : w ∈ Θ.target := hw.1
    have hw2 : Θ.symm w ∈ ψ.source := hw.2
    let z := Θ.symm w
    have hw_eq : w = symHomeomorphFin n (Sym.ofFn z) := by
      have h1 := Θ.right_inv hw1
      rw [hΘ_fun] at h1
      exact h1.symm
    have hmem_vieta : w ∈ nonConvexVietaSet n ↔ z ∈ nonConvexOrderedSet n := by
      rw [nonConvexVietaSet_def, hw_eq]
      constructor
      · rintro ⟨c, hc, hceq⟩
        have hce : c = Sym.ofFn z := (symHomeomorphFin n).injective hceq
        subst hce
        have hz_inj : Function.Injective z := by
          have hcfg := nonConvexSymSet_subset_configSet n hc
          rw [Sym.mem_configSet, Sym.isCollisionFree_ofFn] at hcfg
          exact hcfg
        refine ⟨hz_inj, ?_⟩
        rwa [mem_nonConvexSymSet_iff, symSupport_ofFn] at hc
      · intro hz
        refine ⟨Sym.ofFn z, ?_, rfl⟩
        rw [mem_nonConvexSymSet_iff, symSupport_ofFn]
        exact hz.2
    rw [hmem_vieta, hψ_slice.mem_iff hw2]
    rfl
  · rw [contMDiffOn_iff_contDiffOn] at hψ_cd ⊢
    exact hψ_cd.comp ((hΘ_symm_cd.restrict_scalars ℝ).mono (Set.inter_subset_left))
      fun _ hw ↦ hw.2
  · rw [contMDiffOn_iff_contDiffOn] at hψ_symm_cd ⊢
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    exact ((contDiff_real_vietaMap n).contDiffOn.comp (hψ_symm_cd.mono Set.inter_subset_left)
      fun _ _ ↦ Set.mem_univ _).congr fun y hy ↦ by
      change Θ (ψ.symm y) = vietaMap n (ψ.symm y)
      rw [hΘ_fun]

/-- **Local closedness in Vieta complex coordinates (`main.tex:496–497`, repaired)**: for every
$n > 1$, `nonConvexVietaSet n` is locally closed in $\mathbb{C}^{n+1}$. -/
theorem isLocallyClosed_nonConvexVietaSet {n : ℕ} (hn : 1 < n) :
    IsLocallyClosed (nonConvexVietaSet n) :=
  (isEmbeddedSubmanifold_nonConvexVietaSet hn).isLocallyClosed

/-- **Embedded submanifold structure in real Vieta coordinates (`main.tex:496–497`, repaired)**:
for every $n > 1$, `nonConvexVietaRealSet n` is an $(n + 4)$-dimensional $C^\infty$ embedded
submanifold of $\mathbb{R}^{2(n+1)}$. -/
theorem isEmbeddedSubmanifold_nonConvexVietaRealSet {n : ℕ} (hn : 1 < n) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℝ) ⊤ (n + 4)
      (nonConvexVietaRealSet n) := by
  let A := complexToRealEquiv (n + 1)
  have hfin_E : Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) = 2 * (n + 1) := by simp
  have hfin_C : Module.finrank ℝ (Fin (n + 1) → ℂ) = 2 * (n + 1) := by
    rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm]
  have hd_le : n + 4 ≤ Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) := by omega
  refine (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mpr ⟨hd_le, fun y hy ↦ ?_⟩
  have hy' : A.symm y ∈ nonConvexVietaSet n := by
    rwa [nonConvexVietaRealSet_def, A.image_eq_preimage_symm] at hy
  obtain ⟨e, hsrc, hslice, he_cd, he_symm_cd⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp
      (isEmbeddedSubmanifold_nonConvexVietaSet hn)).2 _ hy'
  let D := Fin (Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) - (n + 4)) → ℝ
  let D' := Fin (Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4)) → ℝ
  have hD_eq : Module.finrank ℝ (Fin (n + 1) → ℂ) - (n + 4) =
      Module.finrank ℝ (Fin (2 * (n + 1)) → ℝ) - (n + 4) := by rw [hfin_C, hfin_E]
  let ΦD : D' ≃L[ℝ] D :=
    (LinearEquiv.ofFinrankEq D' D (by
      dsimp only [D', D]
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, hD_eq])).toContinuousLinearEquiv
  let L : ((Fin (n + 4) → ℝ) × D') ≃L[ℝ] ((Fin (n + 4) → ℝ) × D) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr ΦD
  let e' := (A.symm.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph L.toHomeomorph
  refine ⟨e', ?_, ?_, ?_, ?_⟩
  · simpa [e', OpenPartialHomeomorph.transHomeomorph_source] using hsrc
  · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [OpenPartialHomeomorph.transHomeomorph_source,
      Homeomorph.transOpenPartialHomeomorph_source] at hz
    change A.symm z ∈ e.source at hz
    have hmem : z ∈ nonConvexVietaRealSet n ↔ A.symm z ∈ nonConvexVietaSet n := by
      rw [nonConvexVietaRealSet_def, A.image_eq_preimage_symm]; rfl
    rw [hmem, hslice.mem_iff hz]
    simp [e', L, map_eq_zero_iff ΦD ΦD.injective]
  · rw [contMDiffOn_iff_contDiffOn] at he_cd ⊢
    change ContDiffOn ℝ ⊤ (L ∘ e ∘ A.symm) _
    refine L.contDiff.contDiffOn.comp (he_cd.comp A.symm.contDiff.contDiffOn fun z hz ↦ ?_)
      fun _ _ ↦ Set.mem_univ _
    simpa [e', OpenPartialHomeomorph.transHomeomorph_source] using hz
  · rw [contMDiffOn_iff_contDiffOn] at he_symm_cd ⊢
    change ContDiffOn ℝ ⊤ (A ∘ e.symm ∘ L.symm) _
    refine A.contDiff.contDiffOn.comp (he_symm_cd.comp L.symm.contDiff.contDiffOn fun w hw ↦ ?_)
      fun _ _ ↦ Set.mem_univ _
    simpa [e', OpenPartialHomeomorph.transHomeomorph_target] using hw

/-- **Local closedness in real Vieta coordinates (`main.tex:496–497`, repaired)**: for every
$n > 1$, `nonConvexVietaRealSet n` is locally closed in $\mathbb{R}^{2(n+1)}$. -/
theorem isLocallyClosed_nonConvexVietaRealSet {n : ℕ} (hn : 1 < n) :
    IsLocallyClosed (nonConvexVietaRealSet n) :=
  (isEmbeddedSubmanifold_nonConvexVietaRealSet hn).isLocallyClosed

/-- **Semialgebraic dimension in Vieta coordinates (`main.tex:496–497`, repaired)**: for every
$n > 1$, `TauCeti.semialgebraicDim (nonConvexVietaRealSet n) = (n + 4 : ℕ)`. -/
theorem semialgebraicDim_nonConvexVietaRealSet {n : ℕ} (hn : 1 < n) :
    TauCeti.semialgebraicDim (nonConvexVietaRealSet n) = (n + 4 : ℕ) := by
  obtain ⟨C, _⟩ := (isEmbeddedSubmanifold_nonConvexVietaRealSet hn).exists_inducedManifold
  let _ := C
  have hne : (nonConvexVietaRealSet n).Nonempty := by
    obtain ⟨c, hc⟩ := nonempty_nonConvexConfigSet n
    refine ⟨complexToRealEquiv (n + 1) (symHomeomorphFin n c.1), ?_⟩
    refine ⟨symHomeomorphFin n c.1, ⟨c.1, ?_, rfl⟩, rfl⟩
    simpa [mem_nonConvexSymSet_iff, symSupport_def] using hc
  rw [TauCeti.semialgebraicDim_eq_finrank_of_chartedSpace (Fin (n + 4) → ℝ) hne,
    Module.finrank_fin_fun]

section VietaSubmanifolds

open scoped VietaManifold

/-- **Embedded submanifold structure in $C_{n+1} = \mathrm{Sym}^{n+1}(\mathbb{C})$
(`main.tex:496–497`, repaired)**: in the canonical Vieta manifold structure
`vietaSymChartedSpace n`, for every $n > 1$, `nonConvexSymSet n` is an $(n + 4)$-dimensional
$C^\infty$ embedded submanifold of `Sym ℂ (n + 1)`. -/
theorem isEmbeddedSubmanifold_nonConvexSymSet {n : ℕ} (hn : 1 < n) :
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ (Sym ℂ (n + 1)) ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ (n + 4) (nonConvexSymSet n) := by
  let E := Fin (n + 1) → ℂ
  have hman : IsManifold 𝓘(ℝ, E) ⊤ (Sym ℂ (n + 1)) := (isManifold_vietaSymChartedSpace n).2
  let f := symHomeomorphFin n
  let fd : Sym ℂ (n + 1) ≃ₘ^⊤⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := f.pullbackDiffeomorph 𝓘(ℝ, E) ⊤
  have hsub_def := (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp
    (isEmbeddedSubmanifold_nonConvexVietaSet hn)
  refine ⟨hman, (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mpr ⟨hsub_def.1, fun c₀ hc₀ ↦ ?_⟩⟩
  obtain ⟨ψ, hfc₀_ψ, hψ_slice, hψ_cd, hψ_symm_cd⟩ :=
    hsub_def.2 (f c₀) (Set.mem_image_of_mem f hc₀)
  refine ⟨f.transOpenPartialHomeomorph ψ, hfc₀_ψ, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun c hc ↦ ?_
    rw [Homeomorph.transOpenPartialHomeomorph_source] at hc
    have hmem : c ∈ nonConvexSymSet n ↔ f c ∈ nonConvexVietaSet n :=
      (f.injective.mem_set_image).symm
    rw [hmem, hψ_slice.mem_iff hc]
    rfl
  · have hcoe : (⇑fd : Sym ℂ (n + 1) → E) = f :=
      Homeomorph.coe_pullbackDiffeomorph (I := 𝓘(ℝ, E)) (n := ⊤) f
    have hfun : (⇑(f.transOpenPartialHomeomorph ψ) : Sym ℂ (n + 1) → _) = ψ ∘ fd := by
      funext c; rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply, hcoe]; rfl
    rw [hfun]
    exact hψ_cd.comp fd.contMDiff.contMDiffOn fun c hc ↦ by
      rw [Homeomorph.transOpenPartialHomeomorph_source] at hc
      rwa [hcoe]
  · have hcoe_symm : (⇑fd.symm : E → Sym ℂ (n + 1)) = f.symm :=
      Homeomorph.coe_pullbackDiffeomorph_symm (I := 𝓘(ℝ, E)) (n := ⊤) f
    have hfun_symm : (⇑(f.transOpenPartialHomeomorph ψ).symm : _ → Sym ℂ (n + 1)) =
        fd.symm ∘ ψ.symm := by
      funext w
      rw [Homeomorph.transOpenPartialHomeomorph_symm_apply, Function.comp_apply, hcoe_symm]; rfl
    rw [hfun_symm]
    exact (fd.symm.contMDiff.contMDiffOn (s := Set.univ)).comp
      (hψ_symm_cd.mono (by rw [Homeomorph.transOpenPartialHomeomorph_target]))
      fun _ _ ↦ Set.mem_univ _

/-- **Local closedness in `Sym ℂ (n + 1)` (`main.tex:496–497`, repaired)**: for every $n > 1$,
`nonConvexSymSet n` is locally closed in `Sym ℂ (n + 1)`. -/
theorem isLocallyClosed_nonConvexSymSet {n : ℕ} (hn : 1 < n) :
    IsLocallyClosed (nonConvexSymSet n) :=
  (isEmbeddedSubmanifold_nonConvexSymSet hn).2.isLocallyClosed

/-- **Embedded submanifold structure on `Sym.configSet ℂ (n + 1)` (`main.tex:496–497`, repaired)**:
for every $n > 1$, in the canonical Vieta manifold structure `vietaConfigChartedSpace n`,
`nonConvexConfigSet n` is an $(n + 4)$-dimensional $C^\infty$ embedded submanifold. -/
theorem isEmbeddedSubmanifold_nonConvexConfigSet {n : ℕ} (hn : 1 < n) :
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ ↥(Sym.configSet ℂ (n + 1)) ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ (n + 4)
      (nonConvexConfigSet n) := by
  have : Nonempty ↥(Sym.configSet ℂ (n + 1)) :=
    ⟨Sym.configOfFn ⟨regPoly n, Sym.mem_orderedConfigSet.mpr (regPoly_injective n)⟩⟩
  let E := Fin (n + 1) → ℂ
  let M₁ := ↥(Sym.configSet ℂ (n + 1))
  have hman : IsManifold 𝓘(ℝ, E) ⊤ M₁ := (isManifold_vietaConfigChartedSpace n).2
  have hsub_def := (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp
    (isEmbeddedSubmanifold_nonConvexVietaSet hn)
  refine ⟨hman, (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mpr ⟨hsub_def.1, fun c₀ hc₀ ↦ ?_⟩⟩
  let e₁ : OpenPartialHomeomorph M₁ E := chartAt E c₀
  have hc₀_e₁ : c₀ ∈ e₁.source := mem_chart_source E c₀
  have he₁_coe : (⇑e₁ : M₁ → E) = vietaConfigMap n :=
    (isOpenEmbedding_vietaConfigMap n).singletonChartedSpace_chartAt_eq
  have hc₀_vieta : e₁ c₀ ∈ nonConvexVietaSet n := by
    rw [he₁_coe]
    exact ⟨c₀.1, by simpa [mem_nonConvexSymSet_iff, symSupport_def] using hc₀, rfl⟩
  obtain ⟨ψ, hw₀_ψ, hψ_slice, hψ_cd, hψ_symm_cd⟩ := hsub_def.2 (e₁ c₀) hc₀_vieta
  refine ⟨e₁.trans ψ, ⟨hc₀_e₁, hw₀_ψ⟩, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun c hc ↦ ?_
    have hc2 : e₁ c ∈ ψ.source := hc.2
    have hmem : c ∈ nonConvexConfigSet n ↔ e₁ c ∈ nonConvexVietaSet n := by
      rw [he₁_coe, vietaConfigMap_apply, nonConvexVietaSet_def,
        (symHomeomorphFin n).injective.mem_set_image]
      simp [mem_nonConvexSymSet_iff, symSupport_def]
    rw [hmem, hψ_slice.mem_iff hc2]
    rfl
  · exact hψ_cd.comp ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := c₀)).mono
      (OpenPartialHomeomorph.trans_source e₁ ψ ▸ Set.inter_subset_left))
      fun c hc ↦ hc.2
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm e₁ ψ]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := c₀)).comp
      (hψ_symm_cd.mono (OpenPartialHomeomorph.trans_target e₁ ψ ▸ Set.inter_subset_left))
      fun w hw ↦ hw.2

/-- **Local closedness in `Sym.configSet ℂ (n + 1)` (`main.tex:496–497`, repaired)**: for every
$n > 1$, `nonConvexConfigSet n` is locally closed in `Sym.configSet ℂ (n + 1)`. -/
theorem isLocallyClosed_nonConvexConfigSet {n : ℕ} (hn : 1 < n) :
    IsLocallyClosed (nonConvexConfigSet n) :=
  (isEmbeddedSubmanifold_nonConvexConfigSet hn).2.isLocallyClosed

/-- The unordered non-$n$-convex locus in `Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))`. -/
@[expose] def nonConvexUnorderedConfig (n : ℕ) :
    Set (Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) :=
  {c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1)) |
    ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) c.support}

theorem nonConvexUnorderedConfig_def (n : ℕ) :
    nonConvexUnorderedConfig n = {c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1)) |
      ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) c.support} :=
  rfl

@[simp]
theorem mem_nonConvexUnorderedConfig_iff {n : ℕ}
    {c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))} :
    c ∈ nonConvexUnorderedConfig n ↔ ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) c.support :=
  Iff.rfl

private lemma finHomeomorph_mem_nonConvexConfigSet_iff {n : ℕ}
    (c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) :
    Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1) c ∈
      nonConvexConfigSet n ↔ c ∈ nonConvexUnorderedConfig n := by
  have hsupp : {z : ℂ |
      z ∈ ((Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1) c :
        Sym.configSet ℂ (n + 1)) : Sym ℂ (n + 1))} = c.support := by
    ext z
    exact Topology.UnorderedConfigurationSpace.mem_coe_finHomeomorphSymConfigSet_iff
  simp only [mem_nonConvexConfigSet_iff, mem_nonConvexUnorderedConfig_iff, hsupp]

theorem nonempty_nonConvexUnorderedConfig (n : ℕ) : (nonConvexUnorderedConfig n).Nonempty := by
  obtain ⟨c, hc⟩ := nonempty_nonConvexConfigSet n
  let e := Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1)
  refine ⟨e.symm c, ?_⟩
  rw [← finHomeomorph_mem_nonConvexConfigSet_iff, e.apply_symm_apply]
  exact hc

/-- **Embedded submanifold structure on `UnorderedConfigurationSpace ℂ (Fin (n + 1))`
(`main.tex:496–497`, repaired)**: for every $n > 1$, in the canonical Vieta manifold structure
`vietaUnorderedConfigChartedSpace n`, `nonConvexUnorderedConfig n` is an $(n + 4)$-dimensional
$C^\infty$ embedded submanifold. -/
theorem isEmbeddedSubmanifold_nonConvexUnorderedConfig {n : ℕ} (hn : 1 < n) :
    IsManifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤
      (Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) ∧
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin (n + 1) → ℂ) ⊤ (n + 4)
      (nonConvexUnorderedConfig n) := by
  let E := Fin (n + 1) → ℂ
  let M₂ := Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))
  let f : M₂ ≃ₜ ↥(Sym.configSet ℂ (n + 1)) :=
    Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1)
  obtain ⟨hman₁, hsub₁⟩ := isEmbeddedSubmanifold_nonConvexConfigSet hn
  have hman₂ : IsManifold 𝓘(ℝ, E) ⊤ M₂ := (isManifold_vietaUnorderedConfigChartedSpace n).2
  let fd : M₂ ≃ₘ^⊤⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ ↥(Sym.configSet ℂ (n + 1)) :=
    f.pullbackDiffeomorph 𝓘(ℝ, E) ⊤
  have hsub₁_def := (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mp hsub₁
  refine ⟨hman₂, (Manifold.isEmbeddedSubmanifold_def _ _ _ _).mpr ⟨hsub₁_def.1, fun c₀ hc₀ ↦ ?_⟩⟩
  obtain ⟨ψ, hfc₀_ψ, hψ_slice, hψ_cd, hψ_symm_cd⟩ :=
    hsub₁_def.2 (f c₀) ((finHomeomorph_mem_nonConvexConfigSet_iff c₀).mpr hc₀)
  refine ⟨f.transOpenPartialHomeomorph ψ, hfc₀_ψ, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun c hc ↦ ?_
    rw [Homeomorph.transOpenPartialHomeomorph_source] at hc
    rw [← finHomeomorph_mem_nonConvexConfigSet_iff c, hψ_slice.mem_iff hc]
    rfl
  · have hcoe : (⇑fd : M₂ → ↥(Sym.configSet ℂ (n + 1))) = f :=
      Homeomorph.coe_pullbackDiffeomorph (I := 𝓘(ℝ, E)) (n := ⊤) f
    have hfun : (⇑(f.transOpenPartialHomeomorph ψ) : M₂ → _) = ψ ∘ fd := by
      funext c; rw [Homeomorph.transOpenPartialHomeomorph_apply, Function.comp_apply, hcoe]; rfl
    rw [hfun]
    exact hψ_cd.comp fd.contMDiff.contMDiffOn fun c hc ↦ by
      rw [Homeomorph.transOpenPartialHomeomorph_source] at hc
      rwa [hcoe]
  · have hcoe_symm : (⇑fd.symm : ↥(Sym.configSet ℂ (n + 1)) → M₂) = f.symm :=
      Homeomorph.coe_pullbackDiffeomorph_symm (I := 𝓘(ℝ, E)) (n := ⊤) f
    have hfun_symm : (⇑(f.transOpenPartialHomeomorph ψ).symm : _ → M₂) = fd.symm ∘ ψ.symm := by
      funext w
      rw [Homeomorph.transOpenPartialHomeomorph_symm_apply, Function.comp_apply, hcoe_symm]; rfl
    rw [hfun_symm]
    exact (fd.symm.contMDiff.contMDiffOn (s := Set.univ)).comp
      (hψ_symm_cd.mono (by rw [Homeomorph.transOpenPartialHomeomorph_target]))
      fun _ _ ↦ Set.mem_univ _

/-- **Local closedness in `UnorderedConfigurationSpace ℂ (Fin (n + 1))` (`main.tex:496–497`,
repaired)**: for every $n > 1$, `nonConvexUnorderedConfig n` is locally closed in
`Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))`. -/
theorem isLocallyClosed_nonConvexUnorderedConfig {n : ℕ} (hn : 1 < n) :
    IsLocallyClosed (nonConvexUnorderedConfig n) :=
  (isEmbeddedSubmanifold_nonConvexUnorderedConfig hn).2.isLocallyClosed

end VietaSubmanifolds

/-! ### Section 3.10F: Vieta Real-Algebraic Refutations for Configuration Spaces (`n = 2, 3`) -/

/-- Vieta coordinate embedding of `Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))` into
$\mathbb{C}^{n+1}$. -/
@[expose] noncomputable def vietaUnorderedConfigMap (n : ℕ)
    (c : Topology.UnorderedConfigurationSpace ℂ (Fin (n + 1))) : Fin (n + 1) → ℂ :=
  vietaConfigMap n (Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1) c)

theorem vietaUnorderedConfigMap_def (n : ℕ) :
    vietaUnorderedConfigMap n =
      vietaConfigMap n ∘
        Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1) :=
  rfl

private lemma image_vietaConfigMap_nonConvexConfigSet (n : ℕ) :
    vietaConfigMap n '' nonConvexConfigSet n = nonConvexVietaSet n := by
  rw [vietaConfigMap_def, Set.image_comp]
  change (symHomeomorphFin n) ''
    ((Subtype.val : ↥(Sym.configSet ℂ (n + 1)) → Sym ℂ (n + 1)) ''
      {c : ↥(Sym.configSet ℂ (n + 1)) |
        ¬ IsPolynomiallyConvexDeg₁ (n : ℕ∞) (symSupport (c : Sym ℂ (n + 1)))}) = _
  rw [image_val_nonConvexConfig_eq n, nonConvexVietaSet_def]

private lemma image_vietaUnorderedConfigMap_nonConvex (n : ℕ) :
    vietaUnorderedConfigMap n '' nonConvexUnorderedConfig n = nonConvexVietaSet n := by
  rw [vietaUnorderedConfigMap_def, Set.image_comp]
  have him : Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1) ''
      nonConvexUnorderedConfig n = nonConvexConfigSet n := by
    ext c
    simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (finHomeomorph_mem_nonConvexConfigSet_iff u).mpr hu
    · intro hc
      let f := Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ (n + 1)
      exact ⟨f.symm c, (finHomeomorph_mem_nonConvexConfigSet_iff (f.symm c)).mp
        (by simpa [f] using hc), f.apply_symm_apply c⟩
  rw [him, image_vietaConfigMap_nonConvexConfigSet]

/-- In `Sym.configSet ℂ 3`, the Vieta image of `nonConvexConfigSet 2` is not real algebraic. -/
theorem not_isAlgebraicSet_vieta_nonConvexConfigSet_two (e : (Fin 3 → ℂ) ≃ₜ (Fin 6 → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ ((e ∘ vietaConfigMap 2) '' nonConvexConfigSet 2) := by
  rw [Set.image_comp, image_vietaConfigMap_nonConvexConfigSet, nonConvexVietaSet_def,
    ← Set.image_comp]
  exact not_isAlgebraicSet_vieta_nonConvexSymSet_two e

/-- In `Sym.configSet ℂ 4`, the Vieta image of `nonConvexConfigSet 3` is not real algebraic. -/
theorem not_isAlgebraicSet_vieta_nonConvexConfigSet_three (e : (Fin 4 → ℂ) ≃ₜ (Fin 8 → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ ((e ∘ vietaConfigMap 3) '' nonConvexConfigSet 3) := by
  rw [Set.image_comp, image_vietaConfigMap_nonConvexConfigSet, nonConvexVietaSet_def,
    ← Set.image_comp]
  exact not_isAlgebraicSet_vieta_nonConvexSymSet_three e

/-- In `Topology.UnorderedConfigurationSpace ℂ (Fin 3)`, the Vieta image of
`nonConvexUnorderedConfig 2` is not real algebraic (`main.tex:496–497`). -/
theorem not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_two (e : (Fin 3 → ℂ) ≃ₜ (Fin 6 → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ
      ((e ∘ vietaUnorderedConfigMap 2) '' nonConvexUnorderedConfig 2) := by
  rw [Set.image_comp, image_vietaUnorderedConfigMap_nonConvex, nonConvexVietaSet_def,
    ← Set.image_comp]
  exact not_isAlgebraicSet_vieta_nonConvexSymSet_two e

/-- In `Topology.UnorderedConfigurationSpace ℂ (Fin 4)`, the Vieta image of
`nonConvexUnorderedConfig 3` is not real algebraic (`main.tex:496–497`). -/
theorem not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_three (e : (Fin 4 → ℂ) ≃ₜ (Fin 8 → ℝ)) :
    ¬ MvPolynomial.IsAlgebraicSet ℝ
      ((e ∘ vietaUnorderedConfigMap 3) '' nonConvexUnorderedConfig 3) := by
  rw [Set.image_comp, image_vietaUnorderedConfigMap_nonConvex, nonConvexVietaSet_def,
    ← Set.image_comp]
  exact not_isAlgebraicSet_vieta_nonConvexSymSet_three e

/-- In `Sym.configSet ℂ 3`, `nonConvexConfigSet 2` is not the trace `(e ∘ vietaConfigMap 2)⁻¹' V`
of any real algebraic set `V ⊆ ℝ⁶` (`main.tex:496–497`). -/
theorem not_eq_preimage_isAlgebraicSet_vieta_configSet_two {σ : Type*}
    (e : (Fin 3 → ℂ) ≃ₜ (σ → ℝ)) (V : Set (σ → ℝ)) (hV : MvPolynomial.IsAlgebraicSet ℝ V) :
    nonConvexConfigSet 2 ≠ (e ∘ vietaConfigMap 2) ⁻¹' V :=
  not_eq_preimage_isAlgebraicSet_configSet_two ((symHomeomorphFin 2).trans e) V hV

/-- In `Sym.configSet ℂ 4`, `nonConvexConfigSet 3` is not the trace `(e ∘ vietaConfigMap 3)⁻¹' V`
of any real algebraic set `V ⊆ ℝ⁸` (`main.tex:496–497`). -/
theorem not_eq_preimage_isAlgebraicSet_vieta_configSet_three {σ : Type*}
    (e : (Fin 4 → ℂ) ≃ₜ (σ → ℝ)) (V : Set (σ → ℝ)) (hV : MvPolynomial.IsAlgebraicSet ℝ V) :
    nonConvexConfigSet 3 ≠ (e ∘ vietaConfigMap 3) ⁻¹' V :=
  not_eq_preimage_isAlgebraicSet_configSet_three ((symHomeomorphFin 3).trans e) V hV

/-- In `Topology.UnorderedConfigurationSpace ℂ (Fin 3)`, `nonConvexUnorderedConfig 2` is not the
trace `(e ∘ vietaUnorderedConfigMap 2) ⁻¹' V` of any real algebraic set `V ⊆ ℝ⁶`
(`main.tex:496–497`). -/
theorem not_eq_preimage_isAlgebraicSet_vieta_unorderedConfig_two {σ : Type*}
    (e : (Fin 3 → ℂ) ≃ₜ (σ → ℝ)) (V : Set (σ → ℝ)) (hV : MvPolynomial.IsAlgebraicSet ℝ V) :
    nonConvexUnorderedConfig 2 ≠ (e ∘ vietaUnorderedConfigMap 2) ⁻¹' V := fun heq ↦
  not_isClosed_not_isPolynomiallyConvexDeg₁_two_unorderedConfig (by
    rw [show {c : Topology.UnorderedConfigurationSpace ℂ (Fin 3) |
        ¬ IsPolynomiallyConvexDeg₁ (2 : ℕ∞) c.support} = nonConvexUnorderedConfig 2 from rfl, heq]
    refine hV.isClosed.preimage (e.continuous.comp ?_)
    exact (symHomeomorphFin 2).continuous.comp
      (continuous_subtype_val.comp
        (Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ 3).continuous))

/-- In `Topology.UnorderedConfigurationSpace ℂ (Fin 4)`, `nonConvexUnorderedConfig 3` is not the
trace `(e ∘ vietaUnorderedConfigMap 3) ⁻¹' V` of any real algebraic set `V ⊆ ℝ⁸`
(`main.tex:496–497`). -/
theorem not_eq_preimage_isAlgebraicSet_vieta_unorderedConfig_three {σ : Type*}
    (e : (Fin 4 → ℂ) ≃ₜ (σ → ℝ)) (V : Set (σ → ℝ)) (hV : MvPolynomial.IsAlgebraicSet ℝ V) :
    nonConvexUnorderedConfig 3 ≠ (e ∘ vietaUnorderedConfigMap 3) ⁻¹' V := fun heq ↦
  not_isClosed_not_isPolynomiallyConvexDeg₁_three_unorderedConfig (by
    rw [show {c : Topology.UnorderedConfigurationSpace ℂ (Fin 4) |
        ¬ IsPolynomiallyConvexDeg₁ (3 : ℕ∞) c.support} = nonConvexUnorderedConfig 3 from rfl, heq]
    refine hV.isClosed.preimage (e.continuous.comp ?_)
    exact (symHomeomorphFin 3).continuous.comp
      (continuous_subtype_val.comp
        (Topology.UnorderedConfigurationSpace.finHomeomorphSymConfigSet ℂ 4).continuous))

/-- **Universal real-algebraic refutation in `Sym.configSet` (`main.tex:496–497`)**: there is no
`e : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)` making the Vieta image of
`nonConvexConfigSet n` real algebraic for all $n > 1$. -/
theorem refute_realAlgebraic_nonConvexConfigSet :
    ¬ ∀ (n : ℕ) (_hn : 1 < n),
      ∃ e : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ),
        MvPolynomial.IsAlgebraicSet ℝ ((e ∘ vietaConfigMap n) '' nonConvexConfigSet n) :=
  fun h ↦ let ⟨e, he⟩ := h 2 (by decide); not_isAlgebraicSet_vieta_nonConvexConfigSet_two e he

/-- **Universal trace real-algebraic refutation in `Sym.configSet` (`main.tex:496–497`)**: for
every family `e n : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)` (in particular
`complexToRealEquiv (n + 1)`), `nonConvexConfigSet n` is not the Vieta trace of a real algebraic
set for all $n > 1$. -/
theorem refute_trace_isAlgebraicSet_nonConvexConfigSet
    (e : ∀ n : ℕ, (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)) :
    ¬ ∀ (n : ℕ) (_hn : 1 < n),
      ∃ V : Set (Fin (2 * (n + 1)) → ℝ), MvPolynomial.IsAlgebraicSet ℝ V ∧
        nonConvexConfigSet n = (e n ∘ vietaConfigMap n) ⁻¹' V :=
  fun h ↦ let ⟨V, hV, heq⟩ := h 2 (by decide)
    not_eq_preimage_isAlgebraicSet_vieta_configSet_two (e 2) V hV heq

/-- **Universal real-algebraic refutation in `UnorderedConfigurationSpace` (`main.tex:496–497`)**:
there is no `e : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)` making the Vieta image of
`nonConvexUnorderedConfig n` real algebraic for all $n > 1$. -/
theorem refute_realAlgebraic_nonConvexUnorderedConfig :
    ¬ ∀ (n : ℕ) (_hn : 1 < n),
      ∃ e : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ),
        MvPolynomial.IsAlgebraicSet ℝ
          ((e ∘ vietaUnorderedConfigMap n) '' nonConvexUnorderedConfig n) :=
  fun h ↦ let ⟨e, he⟩ := h 2 (by decide)
    not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_two e he

/-- **Universal trace real-algebraic refutation in `UnorderedConfigurationSpace`
(`main.tex:496–497`)**: for every family `e n : (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)`
(in particular `complexToRealEquiv (n + 1)`), `nonConvexUnorderedConfig n` is not the Vieta trace
of a real algebraic set for all $n > 1$. -/
theorem refute_trace_isAlgebraicSet_nonConvexUnorderedConfig
    (e : ∀ n : ℕ, (Fin (n + 1) → ℂ) ≃ₜ (Fin (2 * (n + 1)) → ℝ)) :
    ¬ ∀ (n : ℕ) (_hn : 1 < n),
      ∃ V : Set (Fin (2 * (n + 1)) → ℝ), MvPolynomial.IsAlgebraicSet ℝ V ∧
        nonConvexUnorderedConfig n = (e n ∘ vietaUnorderedConfigMap n) ⁻¹' V :=
  fun h ↦ let ⟨V, hV, heq⟩ := h 2 (by decide)
    not_eq_preimage_isAlgebraicSet_vieta_unorderedConfig_two (e 2) V hV heq

end Papers.arxiv_2403_14529
