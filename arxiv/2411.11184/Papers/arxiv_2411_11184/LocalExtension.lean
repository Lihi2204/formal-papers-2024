module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2411_11184.BanachGroups
public import Papers.arxiv_2411_11184.Density
public import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
public import TauCeti.Geometry.Lie.Exponential.Generation
public import TauCeti.Geometry.Lie.Exponential.LocalInverse
public import TauCeti.Geometry.Lie.Exponential.Units.BCH
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Local-to-Global Extension, Local BCH Compatibility, and Lemma 2.12

This module formalizes the core building blocks of §2.4 of Yury A. Neretin, *A Lie group
corresponding to the free Lie algebra and its universality* (`arXiv:2411.11184`):

1. A general homomorphic-contraction local-to-global extension theorem extending a continuous local
   homomorphism defined near `1` on a topological group equipped with a contracting family of
   endomorphisms $M_s$ ($s \in [0, 1]$) — in particular $\mathrm{Fr}_n^\xi$ with its scaling
   contraction $\mathcal{M}_s$ — to a global continuous homomorphism.
2. Local Baker–Campbell–Hausdorff ODE compatibility between an arbitrary finite-dimensional real
   Lie group $G$ and any finite-dimensional real representation
   $\rho : \mathfrak{g} \to R$ into a finite-dimensional real normed algebra $R$, proved via the
   exponential differential formula and Grönwall uniqueness.
3. The core existence engine `exists_hom_FrXi_of_faithful_lieRep`, uniqueness on $\mathrm{Fr}_n^\xi$
   (`unique_hom_FrXi`, Theorem 2.11(b)), and the surjectivity lemma for connected $G$.
4. Lemma 2.12 (`l:th`, `main.tex:1400-1508`) for connected linear real Lie groups on both
   $\mathrm{Fr}_n^\xi$ and $\mathrm{Fr}_n^\infty$.

## Main declarations

- `Papers.arxiv_2411_11184.extend_local_hom_of_homomorphic_contraction`,
  `Papers.arxiv_2411_11184.extend_local_hom_FrXi`: local-to-global extension of continuous
  local homomorphisms along a homomorphic contraction.
- `Papers.arxiv_2411_11184.local_bch_compatible_of_lieRep`: local BCH compatibility for a
  finite-dimensional Lie-algebra representation $\rho : \mathfrak{g} \to R$.
- `Papers.arxiv_2411_11184.exists_hom_FrXi_of_faithful_lieRep`: core existence engine producing
  $\Pi : \mathrm{Fr}_n^\xi \to G$ with $\Pi(\exp(z)) = \mathrm{Exp}(\pi(z))$ for $z \in
  \mathfrak{fr}_n$.
- `Papers.arxiv_2411_11184.unique_hom_FrXi`,
  `Papers.arxiv_2411_11184.surjective_of_surjective_lift`: uniqueness on $\mathrm{Fr}_n^\xi$
  (Theorem 2.11(b)) and surjectivity for connected Lie groups.
- `Papers.arxiv_2411_11184.lemma_2_12_FrXi`,
  `Papers.arxiv_2411_11184.lemma_2_12_FrInfty_exists`: Lemma 2.12 (`l:th`) for connected linear
  real Lie groups.

## Source correspondence

- §2.4 (`arXiv:2411.11184`, `main.tex:1318-1532`):
  `unique_hom_FrXi`, `surjective_of_surjective_lift`, `exists_hom_FrXi_of_faithful_lieRep`,
  `lemma_2_12_FrXi`, `lemma_2_12_FrInfty_exists`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace Papers.arxiv_2411_11184

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] TauCeti.normedAlgebraRatOfReal

@[instance_reducible]
private def decidableEqWordLE (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWordLE

private theorem exists_symm_open_nhds_one {Γ : Type*} [TopologicalSpace Γ] [Group Γ]
    [IsTopologicalGroup Γ] {U : Set Γ} (hU : U ∈ 𝓝 (1 : Γ)) :
    ∃ W : Set Γ, IsOpen W ∧ (1 : Γ) ∈ W ∧ (∀ x ∈ W, x⁻¹ ∈ W) ∧
      ∀ x ∈ W, ∀ y ∈ W, x * y ∈ U := by
  obtain ⟨W', hW'open, hW'1, hW'mul⟩ := exists_open_nhds_one_split hU
  exact ⟨W' ∩ Inv.inv ⁻¹' W', hW'open.inter (hW'open.preimage continuous_inv),
    ⟨hW'1, by simpa using hW'1⟩, fun x hx ↦ ⟨hx.2, by simpa using hx.1⟩,
    fun x hx y hy ↦ hW'mul x hx.1 y hy.1⟩

/-! ### Part 1: Homomorphic-Contraction Local-to-Global Extension -/

section HomomorphicContraction

variable {Γ G : Type*} [TopologicalSpace Γ] [Group Γ] [IsTopologicalGroup Γ]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

private def ptIcc (a b : Set.Icc (0 : ℝ) 1) (N k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨a.1 + ((Nat.min k N : ℝ) / (Nat.max N 1 : ℝ)) * (b.1 - a.1), by
    have h1 : 0 ≤ (Nat.min k N : ℝ) / (Nat.max N 1 : ℝ) := by positivity
    have h2 : (Nat.min k N : ℝ) / (Nat.max N 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr <| by
      exact_mod_cast (Nat.min_le_right k N).trans (Nat.le_max_left N 1)
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2]⟩

private theorem ptIcc_zero (a b : Set.Icc (0 : ℝ) 1) (N : ℕ) : ptIcc a b N 0 = a := by
  ext; simp [ptIcc]

private theorem ptIcc_self (a b : Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) :
    ptIcc a b N N = b := by
  ext
  simp only [ptIcc, min_self, Nat.max_eq_left (Nat.succ_le_of_lt hN)]
  rw [div_self (Nat.cast_ne_zero.mpr hN.ne'), one_mul]; ring

private theorem ptIcc_mono {a b : Set.Icc (0 : ℝ) 1} (hab : a ≤ b) (N : ℕ) {i j : ℕ}
    (hij : i ≤ j) : ptIcc a b N i ≤ ptIcc a b N j := by
  change a.1 + ((Nat.min i N : ℝ) / (Nat.max N 1 : ℝ)) * (b.1 - a.1) ≤
    a.1 + ((Nat.min j N : ℝ) / (Nat.max N 1 : ℝ)) * (b.1 - a.1)
  have hba : 0 ≤ b.1 - a.1 := sub_nonneg.mpr hab
  have hmin : (Nat.min i N : ℝ) ≤ (Nat.min j N : ℝ) := by
    exact_mod_cast le_min ((Nat.min_le_left i N).trans hij) (Nat.min_le_right i N)
  nlinarith [div_le_div_of_nonneg_right hmin (by positivity : (0 : ℝ) ≤ Nat.max N 1)]

private theorem ptIcc_dist_le {a b : Set.Icc (0 : ℝ) 1} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : k < N) : |(ptIcc a b N k).1 - (ptIcc a b N (k + 1)).1| ≤ 1 / (N : ℝ) := by
  have hba : 0 ≤ b.1 - a.1 := sub_nonneg.mpr hab
  have hba1 : b.1 - a.1 ≤ 1 := by linarith [a.2.1, b.2.2]
  have hmax : Nat.max N 1 = N := Nat.max_eq_left (Nat.succ_le_of_lt hN)
  have hdiff : (ptIcc a b N k).1 - (ptIcc a b N (k + 1)).1 = -(1 / (N : ℝ)) * (b.1 - a.1) := by
    simp only [ptIcc, hmax, Nat.min_eq_left hk.le, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
    push_cast
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hba]
  calc (1 / (N : ℝ)) * (b.1 - a.1) ≤ (1 / (N : ℝ)) * 1 := by gcongr
    _ = 1 / (N : ℝ) := mul_one _

private theorem ptIcc_mul {a b : Set.Icc (0 : ℝ) 1} {N : ℕ} (hN : 0 < N) {m : ℕ} (hm : 0 < m)
    {k : ℕ} (hk : k ≤ N) : ptIcc a b (N * m) (k * m) = ptIcc a b N k := by
  ext
  simp only [ptIcc, Nat.max_eq_left (Nat.succ_le_of_lt (Nat.mul_pos hN hm)),
    Nat.max_eq_left (Nat.succ_le_of_lt hN), Nat.min_eq_left (Nat.mul_le_mul_right m hk),
    Nat.min_eq_left hk, Nat.cast_mul]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hm.ne')]

/-- Uniform `N`-step development product along `c` from `a` to `b`. -/
private def unifProd (φ : Γ → G) (c : Set.Icc (0 : ℝ) 1 → Γ)
    (a b : Set.Icc (0 : ℝ) 1) (N : ℕ) : G :=
  (List.ofFn fun k : Fin N ↦ φ ((c (ptIcc a b N k.1))⁻¹ * c (ptIcc a b N (k.1 + 1)))).prod

private theorem list_prod_ofFn_succ {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    (List.ofFn fun k : Fin (n + 1) ↦ f k.1).prod =
      (List.ofFn fun k : Fin n ↦ f k.1).prod * f n := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one]; rfl

private theorem list_prod_ofFn_add {M : Type*} [Monoid M] (f : ℕ → M) (p q : ℕ) :
    (List.ofFn fun k : Fin (p + q) ↦ f k.1).prod =
      (List.ofFn fun k : Fin p ↦ f k.1).prod * (List.ofFn fun k : Fin q ↦ f (p + k.1)).prod := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc, list_prod_ofFn_succ, list_prod_ofFn_succ (fun k ↦ f (p + k)),
      ← mul_assoc, ih]

private theorem list_prod_ofFn_mul {M : Type*} [Monoid M] (f : ℕ → M) (N m : ℕ) :
    (List.ofFn fun k : Fin (N * m) ↦ f k.1).prod =
      (List.ofFn fun i : Fin N ↦ (List.ofFn fun j : Fin m ↦ f (i.1 * m + j.1)).prod).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, list_prod_ofFn_add, ih,
      list_prod_ofFn_succ (fun i ↦ (List.ofFn fun j : Fin m ↦ f (i * m + j.1)).prod)]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem unifProd_subdivide {V : Set Γ} {φ : Γ → G}
    (hφ1 : φ 1 = 1) (hφ_mul : ∀ x ∈ V, ∀ y ∈ V, φ (x * y) = φ x * φ y)
    {c : Set.Icc (0 : ℝ) 1 → Γ} {a b : Set.Icc (0 : ℝ) 1} (hab : a ≤ b)
    {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hsmall : ∀ s t : Set.Icc (0 : ℝ) 1, a ≤ s → s ≤ t → t ≤ b → t.1 - s.1 ≤ 1 / (N : ℝ) →
      (c s)⁻¹ * c t ∈ V) :
    unifProd φ c a b (N * m) = unifProd φ c a b N := by
  dsimp only [unifProd]
  rw [list_prod_ofFn_mul (fun k ↦ φ ((c (ptIcc a b (N * m) k))⁻¹ * c (ptIcc a b (N * m) (k + 1))))]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.getElem_ofFn]
  have hi_lt : i < N := by simpa using hi₁
  have hcol : ∀ r ≤ m,
      (List.ofFn fun j : Fin r ↦
        φ ((c (ptIcc a b (N * m) (i * m + j.1)))⁻¹ *
          c (ptIcc a b (N * m) (i * m + j.1 + 1)))).prod =
        φ ((c (ptIcc a b (N * m) (i * m)))⁻¹ * c (ptIcc a b (N * m) (i * m + r))) := by
    intro r
    induction r with
    | zero => intro _; simp [hφ1]
    | succ r ih =>
      intro hr
      rw [list_prod_ofFn_succ (fun j ↦
          φ ((c (ptIcc a b (N * m) (i * m + j)))⁻¹ * c (ptIcc a b (N * m) (i * m + j + 1)))),
        ih (Nat.le_of_succ_le hr)]
      have h0 : a ≤ ptIcc a b (N * m) (i * m) := by
        have hmle := ptIcc_mono hab (N * m) (Nat.zero_le (i * m)); rwa [ptIcc_zero] at hmle
      have h1 : ptIcc a b (N * m) (i * m) ≤ ptIcc a b (N * m) (i * m + r) :=
        ptIcc_mono hab _ (Nat.le_add_right _ _)
      have h2 : ptIcc a b (N * m) (i * m + r) ≤ ptIcc a b (N * m) (i * m + r + 1) :=
        ptIcc_mono hab _ (Nat.le_succ _)
      have h3 : ptIcc a b (N * m) (i * m + r + 1) ≤ ptIcc a b (N * m) ((i + 1) * m) :=
        ptIcc_mono hab _ (by rw [Nat.succ_mul]; omega)
      have h4 : ptIcc a b (N * m) ((i + 1) * m) ≤ b := by
        have hmle := ptIcc_mono hab N (Nat.succ_le_of_lt hi_lt); rw [ptIcc_self a b hN] at hmle
        rwa [ptIcc_mul hN hm (Nat.succ_le_of_lt hi_lt)]
      have hgap : (ptIcc a b N (i + 1)).1 - (ptIcc a b N i).1 ≤ 1 / (N : ℝ) := by
        have hd := ptIcc_dist_le hab hN hi_lt
        have hle : (ptIcc a b N i).1 ≤ (ptIcc a b N (i + 1)).1 := ptIcc_mono hab _ (Nat.le_succ _)
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
      have hstart : ptIcc a b (N * m) (i * m) = ptIcc a b N i := ptIcc_mul hN hm hi_lt.le
      have hend : ptIcc a b (N * m) ((i + 1) * m) = ptIcc a b N (i + 1) :=
        ptIcc_mul hN hm (Nat.succ_le_of_lt hi_lt)
      have hmem1 : (c (ptIcc a b (N * m) (i * m)))⁻¹ * c (ptIcc a b (N * m) (i * m + r)) ∈ V :=
        hsmall _ _ h0 h1 (h2.trans (h3.trans h4)) (by
          have ha1 : (ptIcc a b (N * m) (i * m + r)).1 ≤ (ptIcc a b N (i + 1)).1 :=
            hend ▸ (h2.trans h3)
          rw [hstart]; linarith)
      have hmem2 : (c (ptIcc a b (N * m) (i * m + r)))⁻¹ *
          c (ptIcc a b (N * m) (i * m + r + 1)) ∈ V :=
        hsmall _ _ (h0.trans h1) h2 (h3.trans h4) (by
          have ha1 : (ptIcc a b N i).1 ≤ (ptIcc a b (N * m) (i * m + r)).1 := hstart ▸ h1
          have ha2 : (ptIcc a b (N * m) (i * m + r + 1)).1 ≤ (ptIcc a b N (i + 1)).1 := hend ▸ h3
          linarith)
      rw [← hφ_mul _ hmem1 _ hmem2]; congr 1; group
  rw [hcol m le_rfl, ptIcc_mul hN hm hi_lt.le, show i * m + m = (i + 1) * m by ring,
    ptIcc_mul hN hm (Nat.succ_le_of_lt hi_lt)]

private theorem exists_mesh_of_continuous {W : Set Γ} (hWopen : IsOpen W) (hW1 : (1 : Γ) ∈ W)
    (c : Set.Icc (0 : ℝ) 1 → Γ) (hc : Continuous c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : Set.Icc (0 : ℝ) 1, |s.1 - t.1| < δ → (c s)⁻¹ * c t ∈ W := by
  let U : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) := (fun p ↦ (c p.1)⁻¹ * c p.2) ⁻¹' W
  have hUopen : IsOpen U :=
    hWopen.preimage ((hc.comp continuous_fst).inv.mul (hc.comp continuous_snd))
  have hdiag : ∀ s : Set.Icc (0 : ℝ) 1, ∃ r > (0 : ℝ), Metric.ball s r ×ˢ Metric.ball s r ⊆ U := by
    intro s
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen (s, s) (by simpa [U] using hW1)
    exact ⟨r, hr, fun p hp ↦ hball (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact hp)⟩
  choose r hr_pos hr_sub using hdiag
  obtain ⟨δ, hδ_pos, hleb⟩ :=
    lebesgue_number_lemma_of_metric (isCompact_univ (X := Set.Icc (0 : ℝ) 1))
      (fun s : Set.Icc (0 : ℝ) 1 ↦ Metric.isOpen_ball (x := s) (ε := r s))
      (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hr_pos s)⟩)
  refine ⟨δ, hδ_pos, fun s t hst ↦ ?_⟩
  obtain ⟨u, hu⟩ := hleb s (Set.mem_univ s)
  exact hr_sub u (Set.mk_mem_prod (hu (Metric.mem_ball_self hδ_pos))
    (hu (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; exact hst)))

private theorem inv_floor_add_one_lt {δ : ℝ} (hδ : 0 < δ) :
    1 / ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) < δ := by
  have hpos : (0 : ℝ) < ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 / δ < ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / δ)
  linarith [(div_lt_iff₀ hδ).mp h1]

/-- **Homomorphic-Contraction Local-to-Global Extension Theorem**:
Let `Γ` and `G` be topological groups, `M : [0, 1] → (Γ →* Γ)` a jointly continuous semigroup of
endomorphisms contracting `Γ` to `1` (`M 0 = 1`, `M 1 = id`, `M u (M s g) = M (u * s) g`), and
`φ : Γ → G` a local homomorphism on an open symmetric neighborhood `V` of `1` that is continuous at
`1`. Then `φ` extends to a global continuous homomorphism `F : Γ →ₜ* G` agreeing with `φ` on a
neighborhood of `1`. -/
theorem extend_local_hom_of_homomorphic_contraction
    (M : Set.Icc (0 : ℝ) 1 → Γ →* Γ)
    (hM_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Γ ↦ M p.1 p.2))
    (hM_zero : ∀ g : Γ, M ⟨0, le_rfl, zero_le_one⟩ g = 1)
    (hM_one : ∀ g : Γ, M ⟨1, zero_le_one, le_rfl⟩ g = g)
    (hM_comp : ∀ (u s : Set.Icc (0 : ℝ) 1) (g : Γ),
      M u (M s g) = M ⟨u.1 * s.1, mul_nonneg u.2.1 s.2.1,
        (mul_le_mul_of_nonneg_right u.2.2 s.2.1).trans (by simpa [one_mul] using s.2.2)⟩ g)
    {V : Set Γ} (hVopen : IsOpen V) (hV1 : (1 : Γ) ∈ V)
    (hVsymm : ∀ x ∈ V, x⁻¹ ∈ V)
    {φ : Γ → G} (hφ_cont : ContinuousAt φ 1) (hφ1 : φ 1 = 1)
    (hφ_mul : ∀ x ∈ V, ∀ y ∈ V, φ (x * y) = φ x * φ y) :
    ∃ F : Γ →ₜ* G, ∀ᶠ g in 𝓝 (1 : Γ), F g = φ g := by
  have hφ_inv : ∀ x ∈ V, φ x⁻¹ = (φ x)⁻¹ := fun x hx ↦ by
    have h := hφ_mul x hx x⁻¹ (hVsymm x hx)
    rw [mul_inv_cancel, hφ1] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  let curve : Γ → Set.Icc (0 : ℝ) 1 → Γ := fun g s ↦ M s g
  have hcurve_cont : ∀ g : Γ, Continuous (curve g) := fun g ↦
    hM_cont.comp (continuous_id.prodMk continuous_const)
  let s0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let s1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let meshN : Γ → ℕ := fun g ↦
    Nat.floor (1 / (exists_mesh_of_continuous hVopen hV1 (curve g) (hcurve_cont g)).choose) + 1
  have hmeshN_pos : ∀ g, 0 < meshN g := fun _ ↦ Nat.succ_pos _
  have hmeshN_small : ∀ g (s t : Set.Icc (0 : ℝ) 1), |s.1 - t.1| ≤ 1 / (meshN g : ℝ) →
      (curve g s)⁻¹ * curve g t ∈ V := fun g s t hst ↦ by
    have hsp := (exists_mesh_of_continuous hVopen hV1 (curve g) (hcurve_cont g)).choose_spec
    exact hsp.2 s t (lt_of_le_of_lt hst (inv_floor_add_one_lt hsp.1))
  let f : Γ → G := fun g ↦ unifProd φ (curve g) s0 s1 (meshN g)
  have hf_eq_unif : ∀ (g : Γ) (N : ℕ) (hN : 0 < N),
      (∀ s t : Set.Icc (0 : ℝ) 1, s ≤ t → t.1 - s.1 ≤ 1 / (N : ℝ) →
        (curve g s)⁻¹ * curve g t ∈ V) →
      f g = unifProd φ (curve g) s0 s1 N := fun g N hN hsmall ↦ by
    have h1 : unifProd φ (curve g) s0 s1 (meshN g * N) = unifProd φ (curve g) s0 s1 (meshN g) :=
      unifProd_subdivide hφ1 hφ_mul (show s0 ≤ s1 from zero_le_one) (hmeshN_pos g) hN
        (fun s t _ hst _ hgap ↦ hmeshN_small g s t (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show s.1 ≤ t.1 from hst))]; exact hgap))
    have h2 : unifProd φ (curve g) s0 s1 (N * meshN g) = unifProd φ (curve g) s0 s1 N :=
      unifProd_subdivide hφ1 hφ_mul (show s0 ≤ s1 from zero_le_one) hN (hmeshN_pos g)
        (fun s t _ hst _ hgap ↦ hsmall s t hst hgap)
    dsimp only [f]; rw [← h1, Nat.mul_comm, h2]
  have hf_scale_unif : ∀ (g : Γ) (s : Set.Icc (0 : ℝ) 1) (N : ℕ) (hN : 0 < N),
      (∀ u v : Set.Icc (0 : ℝ) 1, u ≤ v → v.1 - u.1 ≤ 1 / (N : ℝ) →
        (curve g u)⁻¹ * curve g v ∈ V) →
      f (M s g) = unifProd φ (curve g) s0 s N := fun g s N hN hsmall ↦ by
    have hsmall_s : ∀ u v : Set.Icc (0 : ℝ) 1, u ≤ v → v.1 - u.1 ≤ 1 / (N : ℝ) →
        (curve (M s g) u)⁻¹ * curve (M s g) v ∈ V := fun u v huv hgap ↦ by
      let us : Set.Icc (0 : ℝ) 1 := ⟨u.1 * s.1, mul_nonneg u.2.1 s.2.1,
        (mul_le_mul_of_nonneg_right u.2.2 s.2.1).trans (by simpa [one_mul] using s.2.2)⟩
      let vs : Set.Icc (0 : ℝ) 1 := ⟨v.1 * s.1, mul_nonneg v.2.1 s.2.1,
        (mul_le_mul_of_nonneg_right v.2.2 s.2.1).trans (by simpa [one_mul] using s.2.2)⟩
      have h2 : vs.1 - us.1 ≤ 1 / (N : ℝ) := by
        change v.1 * s.1 - u.1 * s.1 ≤ 1 / (N : ℝ)
        rw [← sub_mul]
        calc (v.1 - u.1) * s.1 ≤ (v.1 - u.1) * 1 :=
              mul_le_mul_of_nonneg_left s.2.2 (sub_nonneg.mpr huv)
          _ ≤ 1 / (N : ℝ) := by simpa using hgap
      simpa only [curve, hM_comp] using hsmall us vs (mul_le_mul_of_nonneg_right huv s.2.1) h2
    rw [hf_eq_unif (M s g) N hN hsmall_s]
    dsimp only [unifProd]; congr 1
    refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    simp only [List.getElem_ofFn, curve, hM_comp]
    have hmax : Nat.max N 1 = N := Nat.max_eq_left (Nat.succ_le_of_lt hN)
    have hpt : ∀ k : ℕ,
        (⟨(ptIcc s0 s1 N k).1 * s.1, mul_nonneg (ptIcc s0 s1 N k).2.1 s.2.1,
          (mul_le_mul_of_nonneg_right (ptIcc s0 s1 N k).2.2 s.2.1).trans
            (by simpa [one_mul] using s.2.2)⟩ : Set.Icc (0 : ℝ) 1) = ptIcc s0 s N k :=
      fun k ↦ by ext; simp [ptIcc, s0, s1, hmax]
    rw [hpt i, hpt (i + 1)]
  obtain ⟨W₁, hW₁open, hW₁1, hW₁symm, hW₁mul⟩ :=
    exists_symm_open_nhds_one (hVopen.mem_nhds hV1)
  have hM_tube : ∃ U₀ : Set Γ, IsOpen U₀ ∧ (1 : Γ) ∈ U₀ ∧
      ∀ g ∈ U₀, ∀ s : Set.Icc (0 : ℝ) 1, M s g ∈ W₁ := by
    have hpre : IsOpen {p : Set.Icc (0 : ℝ) 1 × Γ | M p.1 p.2 ∈ W₁} := hW₁open.preimage hM_cont
    have hsub : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({(1 : Γ)} : Set Γ) ⊆
        {p : Set.Icc (0 : ℝ) 1 × Γ | M p.1 p.2 ∈ W₁} := by
      rintro ⟨s, g⟩ ⟨_, hg⟩; rw [Set.mem_singleton_iff] at hg; subst hg; simpa using hW₁1
    obtain ⟨U₁, U₀, _, hU₀open, hU₁, h1U₀, hprod⟩ :=
      generalized_tube_lemma (isCompact_univ (X := Set.Icc (0 : ℝ) 1)) isCompact_singleton hpre hsub
    exact ⟨U₀, hU₀open, h1U₀ rfl, fun g hg s ↦ hprod (Set.mk_mem_prod (hU₁ (Set.mem_univ s)) hg)⟩
  obtain ⟨U₀, hU₀open, hU₀1, hU₀_sub⟩ := hM_tube
  have hf_local : ∀ g ∈ U₀, f g = φ g := fun g hg ↦ by
    have hsub : ∀ s t : Set.Icc (0 : ℝ) 1, s ≤ t → t.1 - s.1 ≤ 1 / ((1 : ℕ) : ℝ) →
        (curve g s)⁻¹ * curve g t ∈ V :=
      fun s t _ _ ↦ hW₁mul _ (hW₁symm _ (hU₀_sub g hg s)) _ (hU₀_sub g hg t)
    rw [hf_eq_unif g 1 zero_lt_one hsub]
    dsimp only [unifProd]
    rw [list_prod_ofFn_succ (fun k ↦
      φ ((curve g (ptIcc s0 s1 1 k))⁻¹ * curve g (ptIcc s0 s1 1 (k + 1)))),
      List.ofFn_zero, List.prod_nil, one_mul, ptIcc_zero, zero_add, ptIcc_self _ _ zero_lt_one]
    change φ ((M s0 g)⁻¹ * M s1 g) = φ g
    rw [hM_zero g, hM_one g, inv_one, one_mul]
  have hf_step : ∀ (g : Γ) (s : Set.Icc (0 : ℝ) 1), ∀ᶠ t in 𝓝 s,
      f (M t g) = f (M s g) * φ ((M s g)⁻¹ * M t g) := fun g s ↦ by
    obtain ⟨W₃, hW₃open, hW₃1, _, hW₃mul⟩ := exists_symm_open_nhds_one (hVopen.mem_nhds hV1)
    have hW₃sub : ∀ x ∈ W₃, x ∈ V := fun x hx ↦ by simpa using hW₃mul x hx 1 hW₃1
    obtain ⟨δ₃, hδ₃_pos, hmesh₃⟩ := exists_mesh_of_continuous hW₃open hW₃1 (curve g) (hcurve_cont g)
    let N := Nat.floor (1 / δ₃) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hNδ : 1 / (N : ℝ) < δ₃ := inv_floor_add_one_lt hδ₃_pos
    have hsmall : ∀ u v : Set.Icc (0 : ℝ) 1, u ≤ v → v.1 - u.1 ≤ 1 / (N : ℝ) →
        (curve g u)⁻¹ * curve g v ∈ V := fun u v huv hgap ↦
      hW₃sub _ (hmesh₃ u v (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show u.1 ≤ v.1 from huv))]
        exact lt_of_le_of_lt hgap hNδ))
    filter_upwards [Metric.ball_mem_nhds s hδ₃_pos] with t ht
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht
    rw [hf_scale_unif g t N hN_pos hsmall, hf_scale_unif g s N hN_pos hsmall]
    dsimp only [unifProd]
    have hstep_ind : ∀ k ≤ N,
        (List.ofFn fun i : Fin k ↦
          φ ((curve g (ptIcc s0 t N i.1))⁻¹ * curve g (ptIcc s0 t N (i.1 + 1)))).prod =
        (List.ofFn fun i : Fin k ↦
          φ ((curve g (ptIcc s0 s N i.1))⁻¹ * curve g (ptIcc s0 s N (i.1 + 1)))).prod *
          φ ((curve g (ptIcc s0 s N k))⁻¹ * curve g (ptIcc s0 t N k)) := by
      intro k
      induction k with
      | zero => intro _; simp [ptIcc_zero, hφ1]
      | succ k ih =>
        intro hk
        rw [list_prod_ofFn_succ (fun i ↦
              φ ((curve g (ptIcc s0 t N i))⁻¹ * curve g (ptIcc s0 t N (i + 1)))),
          list_prod_ofFn_succ (fun i ↦
              φ ((curve g (ptIcc s0 s N i))⁻¹ * curve g (ptIcc s0 s N (i + 1)))),
          ih (Nat.le_of_succ_le hk), mul_assoc, mul_assoc]
        congr 1
        have hklt : k < N := Nat.lt_of_succ_le hk
        have hdist : ∀ j ≤ N, |(ptIcc s0 s N j).1 - (ptIcc s0 t N j).1| < δ₃ := fun j hj ↦ by
          have heq : (ptIcc s0 s N j).1 - (ptIcc s0 t N j).1 =
              ((j : ℝ) / (N : ℝ)) * (s.1 - t.1) := by
            simp only [ptIcc, s0, Nat.max_eq_left (Nat.succ_le_of_lt hN_pos), Nat.min_eq_left hj]
            ring
          rw [heq, abs_mul, abs_of_nonneg (by positivity)]
          have hjN : (j : ℝ) / (N : ℝ) ≤ 1 :=
            (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hj)
          calc ((j : ℝ) / (N : ℝ)) * |s.1 - t.1| ≤ 1 * |s.1 - t.1| := by gcongr
            _ = |t.1 - s.1| := by rw [one_mul, abs_sub_comm]
            _ < δ₃ := ht
        have ha := hmesh₃ _ _ (hdist k hklt.le)
        have hb := hmesh₃ _ _
          (lt_of_le_of_lt (ptIcc_dist_le (show s0 ≤ t from t.2.1) hN_pos hklt) hNδ)
        have hc1 := hmesh₃ _ _
          (lt_of_le_of_lt (ptIcc_dist_le (show s0 ≤ s from s.2.1) hN_pos hklt) hNδ)
        have hd := hmesh₃ _ _ (hdist (k + 1) hk)
        rw [← hφ_mul _ (hW₃sub _ ha) _ (hW₃sub _ hb), ← hφ_mul _ (hW₃sub _ hc1) _ (hW₃sub _ hd)]
        congr 1; group
    simpa only [ptIcc_self _ _ hN_pos] using hstep_ind N le_rfl
  obtain ⟨W₂, hW₂open, hW₂1, hW₂symm, hW₂mul⟩ := exists_symm_open_nhds_one (hW₁open.mem_nhds hW₁1)
  have hW₂mul2 : ∀ a ∈ W₂, ∀ b ∈ W₂, a * b ∈ V := fun a ha b hb ↦ by
    simpa using hW₁mul _ (hW₂mul a ha b hb) 1 hW₁1
  have hW₂subV : ∀ x ∈ W₂, x ∈ V := fun x hx ↦ by simpa using hW₂mul2 x hx 1 hW₂1
  have hconj_step : ∀ c ∈ W₂, ∀ᶠ x in 𝓝 (1 : Γ), φ (c⁻¹ * x * c) = (φ c)⁻¹ * φ x * φ c := by
    intro c hc
    filter_upwards [hW₂open.mem_nhds hW₂1] with x hx
    rw [hφ_mul _ (hW₂mul2 c⁻¹ (hW₂symm c hc) x hx) c (hW₂subV c hc),
      hφ_mul _ (hW₂subV c⁻¹ (hW₂symm c hc)) _ (hW₂subV x hx), hφ_inv c (hW₂subV c hc)]
  have hconj : ∀ y : Γ, ∀ᶠ x in 𝓝 (1 : Γ), φ (y⁻¹ * x * y) = (f y)⁻¹ * φ x * f y := fun y ↦ by
    obtain ⟨δ, hδ_pos, hmesh⟩ := exists_mesh_of_continuous hW₂open hW₂1 (curve y) (hcurve_cont y)
    let N := Nat.floor (1 / δ) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    have hNδ : 1 / (N : ℝ) < δ := inv_floor_add_one_lt hδ_pos
    have hfy : f y = unifProd φ (curve y) s0 s1 N :=
      hf_eq_unif y N hN_pos fun s t hst hgap ↦ hW₂subV _ (hmesh s t (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show s.1 ≤ t.1 from hst))]
        exact lt_of_le_of_lt hgap hNδ))
    have htele : ∀ k ≤ N,
        let z := (curve y s0)⁻¹ * curve y (ptIcc s0 s1 N k)
        let P := (List.ofFn fun i : Fin k ↦
          φ ((curve y (ptIcc s0 s1 N i.1))⁻¹ * curve y (ptIcc s0 s1 N (i.1 + 1)))).prod
        ∀ᶠ x in 𝓝 (1 : Γ), φ (z⁻¹ * x * z) = P⁻¹ * φ x * P := by
      intro k
      induction k with
      | zero =>
        intro _; dsimp only
        exact Filter.Eventually.of_forall fun x ↦ by
          simp only [ptIcc_zero, inv_mul_cancel, inv_one, one_mul, mul_one, List.ofFn_zero,
            List.prod_nil]
      | succ k ih =>
        intro hk; dsimp only
        have hklt : k < N := Nat.lt_of_succ_le hk
        let z₁ := (curve y s0)⁻¹ * curve y (ptIcc s0 s1 N k)
        let cₖ := (curve y (ptIcc s0 s1 N k))⁻¹ * curve y (ptIcc s0 s1 N (k + 1))
        have hz : (curve y s0)⁻¹ * curve y (ptIcc s0 s1 N (k + 1)) = z₁ * cₖ := by
          dsimp [z₁, cₖ]; group
        have hcₖ : cₖ ∈ W₂ := hmesh _ _
          (lt_of_le_of_lt (ptIcc_dist_le (show s0 ≤ s1 from zero_le_one) hN_pos hklt) hNδ)
        have hcont_conj : Filter.Tendsto (fun x : Γ ↦ z₁⁻¹ * x * z₁) (𝓝 1) (𝓝 1) := by
          have hc : Continuous (fun x : Γ ↦ z₁⁻¹ * x * z₁) :=
            (continuous_const.mul continuous_id).mul continuous_const
          simpa using hc.tendsto 1
        filter_upwards [ih (Nat.le_of_succ_le hk),
          hcont_conj.eventually (hconj_step cₖ hcₖ)] with x hx₁ hx₂
        rw [hz, mul_inv_rev, list_prod_ofFn_succ (fun i ↦
          φ ((curve y (ptIcc s0 s1 N i))⁻¹ * curve y (ptIcc s0 s1 N (i + 1))))]
        have heq1 : cₖ⁻¹ * z₁⁻¹ * x * (z₁ * cₖ) = cₖ⁻¹ * (z₁⁻¹ * x * z₁) * cₖ := by group
        rw [heq1, hx₂, hx₁]; simp only [mul_inv_rev, mul_assoc]; rfl
    have hres := htele N le_rfl; dsimp only at hres
    rw [ptIcc_self _ _ hN_pos, show curve y s0 = 1 from hM_zero y,
      show curve y s1 = y from hM_one y, inv_one, one_mul] at hres
    simpa only [hfy, unifProd] using hres
  have hf_mul : ∀ g h : Γ, f (g * h) = f g * f h := fun g h ↦ by
    let ψ : Set.Icc (0 : ℝ) 1 → G := fun s ↦ f (M s (g * h)) * (f (M s g) * f (M s h))⁻¹
    have hloc : IsLocallyConstant ψ := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s
      have hcont_a : Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦ (M s g)⁻¹ * M t g) (𝓝 s) (𝓝 1) := by
        have h : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (M s g)⁻¹ * M t g) :=
          continuous_const.mul (hcurve_cont g)
        simpa only [inv_mul_cancel] using h.tendsto s
      have hcont_b : Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦ (M s h)⁻¹ * M t h) (𝓝 s) (𝓝 1) := by
        have h : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ (M s h)⁻¹ * M t h) :=
          continuous_const.mul (hcurve_cont h)
        simpa only [inv_mul_cancel] using h.tendsto s
      have hcont_conj : Tendsto
          (fun t : Set.Icc (0 : ℝ) 1 ↦ (M s h)⁻¹ * ((M s g)⁻¹ * M t g) * M s h) (𝓝 s) (𝓝 1) := by
        have h1 : Tendsto (fun x : Γ ↦ (M s h)⁻¹ * x * M s h) (𝓝 1) (𝓝 1) := by
          have hc : Continuous (fun x : Γ ↦ (M s h)⁻¹ * x * M s h) :=
            (continuous_const.mul continuous_id).mul continuous_const
          simpa using hc.tendsto 1
        simpa only [Function.comp_def] using h1.comp hcont_a
      filter_upwards [hf_step (g * h) s, hf_step g s, hf_step h s,
        hcont_a.eventually (hconj (M s h)),
        hcont_conj.eventually (hVopen.mem_nhds hV1),
        hcont_b.eventually (hVopen.mem_nhds hV1)] with t hgh hg hh hcj hmem1 hmem2
      dsimp only [ψ]; rw [hgh, hg, hh]
      have hprod : (M s (g * h))⁻¹ * M t (g * h) =
          ((M s h)⁻¹ * ((M s g)⁻¹ * M t g) * M s h) * ((M s h)⁻¹ * M t h) := by
        rw [map_mul, map_mul]; group
      rw [hprod, hφ_mul _ hmem1 _ hmem2, hcj]; group
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have heq := hloc.apply_eq_of_preconnectedSpace s1 s0
    dsimp only [ψ] at heq
    rw [hM_one, hM_one, hM_one, hM_zero, hM_zero, hM_zero, (hf_local 1 hU₀1).trans hφ1,
      mul_one, inv_one, mul_one] at heq
    exact mul_inv_eq_one.mp heq
  let Fhom : Γ →* G := MonoidHom.mk' f hf_mul
  have hcontAt1 : ContinuousAt Fhom 1 :=
    hφ_cont.congr (Filter.eventually_of_mem (hU₀open.mem_nhds hU₀1) fun g hg ↦ (hf_local g hg).symm)
  exact ⟨⟨Fhom, continuous_of_continuousAt_one Fhom hcontAt1⟩,
    Filter.eventually_of_mem (hU₀open.mem_nhds hU₀1) fun g hg ↦ hf_local g hg⟩

/-- Specialization of `extend_local_hom_of_homomorphic_contraction` to the Banach–Lie group
$\mathrm{Fr}_n^\xi$ using its scaling contraction $\mathcal{M}_s$. -/
theorem extend_local_hom_FrXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ}
    {V : Set (FrXi n ξ hξ)} (hVopen : IsOpen V) (hV1 : (1 : FrXi n ξ hξ) ∈ V)
    (hVsymm : ∀ x ∈ V, x⁻¹ ∈ V)
    {φ : FrXi n ξ hξ → G} (hφ_cont : ContinuousAt φ 1) (hφ1 : φ 1 = 1)
    (hφ_mul : ∀ x ∈ V, ∀ y ∈ V, φ (x * y) = φ x * φ y) :
    ∃ F : FrXi n ξ hξ →ₜ* G, ∀ᶠ g in 𝓝 (1 : FrXi n ξ hξ), F g = φ g := by
  let M : Set.Icc (0 : ℝ) 1 → FrXi n ξ hξ →* FrXi n ξ hξ := fun s ↦
    { toFun := fun g ↦ ⟨dilationXi s.1 (abs_le.mpr ⟨by linarith [s.2.1], s.2.2⟩) g.1,
        mem_FrXiSet.mpr (by
          rw [val_dilationXi]; exact dilation_mem_FrCompleteSet s.1 (mem_FrXiSet.mp g.2))⟩
      map_one' := Subtype.ext (by simp [FrXi.coe_one])
      map_mul' := fun g h ↦ Subtype.ext (by simp [FrXi.coe_mul]) }
  refine extend_local_hom_of_homomorphic_contraction M ?_ ?_ ?_ ?_ hVopen hV1 hVsymm
    hφ_cont hφ1 hφ_mul
  · exact Continuous.subtype_mk
      ((continuous_dilationXi_Icc n ξ hξ).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  · intro g; apply Subtype.ext; apply AfrXi.ext
    change (dilationXi 0 _ g.1).val = (1 : FrXi n ξ hξ).1.val
    rw [val_dilationXi, FrXi.coe_one, AfrXi.val_one]; ext α
    rw [coeff_dilation, coeff_one_eq_ite]
    split_ifs with hα
    · subst hα; simp [coeff_one_of_mem_FrCompleteSet (mem_FrXiSet.mp g.2)]
    · simp [wordLength_eq_zero.not.mpr hα]
  · intro g; apply Subtype.ext; apply AfrXi.ext
    change (dilationXi 1 _ g.1).val = g.1.val; rw [val_dilationXi, dilation_one_param]
  · intro u s g; apply Subtype.ext; apply AfrXi.ext
    change (dilationXi u.1 _ (dilationXi s.1 _ g.1)).val = (dilationXi (u.1 * s.1) _ g.1).val
    simp [dilation_dilation]

end HomomorphicContraction

/-! ### Part 2: Local Baker–Campbell–Hausdorff ODE Compatibility -/

section LocalBCHODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

private theorem analyticAt_oneSubExpNegDivSelf {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a : A) :
    AnalyticAt ℝ (oneSubExpNegDivSelf ℝ : A → A) a := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1).factorial : ℝ)⁻¹
  let p : FormalMultilinearSeries ℝ A A := FormalMultilinearSeries.ofScalars A c
  have hp_rad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto A c
      (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    have hrat : (fun n : ℕ ↦ ‖c n.succ‖ / ‖c n‖) = fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ := by
      funext n; dsimp only [c]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
        abs_of_pos (by positivity), Nat.succ_eq_add_one, Nat.factorial_succ, Nat.cast_mul,
        mul_inv, mul_div_cancel_right₀ _ (by positivity)]
    rw [hrat]
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
  have hsum_neg :
      HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := A) c) p 0 ⊤ :=
    hp_rad ▸ p.hasFPowerSeriesOnBall (hp_rad ▸ ENNReal.zero_lt_top)
  have hcomp : AnalyticAt ℝ (fun x : A ↦ FormalMultilinearSeries.ofScalarsSum (E := A) c (-x)) a :=
    (hsum_neg.analyticAt_of_mem (Metric.mem_eball.mpr (by simp))).comp analyticAt_id.neg
  have hfun : (fun x : A ↦ FormalMultilinearSeries.ofScalarsSum (E := A) c (-x)) =
      oneSubExpNegDivSelf ℝ := funext fun x ↦ by
    rw [oneSubExpNegDivSelf_eq_tsum, FormalMultilinearSeries.ofScalars_sum_eq]
  rwa [hfun] at hcomp

private theorem map_oneSubExpNegDivSelf_ad {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R]
    (ρ : let _ : LieRing R := LieRing.ofAssociativeRing
      let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
      LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R)
    (X Y : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
    ρ (oneSubExpNegDivSelf ℝ
        (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X)) Y) =
      TauCeti.Lie.banachDexpFactor (ρ X) (ρ Y) := by
  let _ : LieRing R := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  dsimp only
  let A : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
    LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X)
  let B : R →L[ℝ] R := TauCeti.Lie.continuousCommutator ℝ (ρ X)
  have hpow : ∀ m : ℕ, ρ (((-A) ^ m) Y) = ((-B) ^ m) (ρ Y) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, neg_apply, neg_apply, map_neg]
      congr 1
      have had : A (((-A) ^ m) Y) = ⁅X, ((-A) ^ m) Y⁆ := rfl
      have hcomm : B (((-B) ^ m) (ρ Y)) = ρ X * ((-B) ^ m) (ρ Y) - ((-B) ^ m) (ρ Y) * ρ X :=
        TauCeti.Lie.continuousCommutator_apply ℝ (ρ X) (((-B) ^ m) (ρ Y))
      rw [had, hcomm, ρ.map_lie, ih, LieRing.of_associative_ring_bracket]
  rw [oneSubExpNegDivSelf_eq_tsum, TauCeti.Lie.banachDexpFactor_eq_oneSubExpNegDivSelf,
    oneSubExpNegDivSelf_eq_tsum]
  have hsumA := (summable_oneSubExpNegDivSelf (𝕂 := ℝ) A).mapL
    (ContinuousLinearMap.apply ℝ (LeftInvariantDerivation I G) Y)
  have hsumB := (summable_oneSubExpNegDivSelf (𝕂 := ℝ) B).mapL (ContinuousLinearMap.apply ℝ R (ρ Y))
  have h1 : (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • (-A) ^ n) Y =
      ∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • ((-A) ^ n) Y := by
    simpa [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ (LeftInvariantDerivation I G) Y).map_tsum
        (summable_oneSubExpNegDivSelf (𝕂 := ℝ) A)
  have h2 : (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • (-B) ^ n) (ρ Y) =
      ∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • ((-B) ^ n) (ρ Y) := by
    simpa [ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ R (ρ Y)).map_tsum (summable_oneSubExpNegDivSelf (𝕂 := ℝ) B)
  rw [h1, h2]
  have hmap := hsumA.hasSum.map ρ.toAddMonoidHom ρ.toLinearMap.continuous_of_finiteDimensional
  have hmap' : HasSum (fun n : ℕ ↦ ((n + 1).factorial⁻¹ : ℝ) • ((-B) ^ n) (ρ Y))
      (ρ (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • ((-A) ^ n) Y)) := by
    convert hmap using 1
    · exact (funext fun n ↦ by
        change ρ (((n + 1).factorial⁻¹ : ℝ) • ((-A) ^ n) Y) = _
        rw [map_smul, hpow n]).symm
    · rfl
  exact hmap'.unique (by simpa [ContinuousLinearMap.apply_apply] using hsumB.hasSum)

private theorem oneSubExpNegDivSelf_ad_deriv_eq {X : ℝ → LeftInvariantDerivation I G}
    {X₀ Y v : LeftInvariantDerivation I G} {t₀ : ℝ}
    (hX : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
      HasDerivAt X v t₀)
    (heq : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
      (fun t : ℝ ↦ lieExp (I := I) (X t)) =ᶠ[𝓝 t₀]
        fun t : ℝ ↦ lieExp (I := I) X₀ * lieExp (I := I) (t • Y)) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    oneSubExpNegDivSelf ℝ
      (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) (X t₀))) v =
      Y := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  dsimp only
  let 𝔤 := LeftInvariantDerivation I G
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hX_md : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔤) X t₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (X t₀)).symm v)) :=
    hX.hasFDerivAt.hasMFDerivAt
  have hExp_md : HasMFDerivAt 𝓘(ℝ, 𝔤) I (lieExp (I := I) (G := G)) (X t₀)
      (mfderiv 𝓘(ℝ, 𝔤) I (lieExp (I := I) (G := G)) (X t₀)) :=
    ((contMDiff_lieExp (I := I) (G := G)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hlhs_md := hExp_md.comp t₀ hX_md
  have hval_eq : lieExp (I := I) (X t₀) =
      lieExp (I := I) X₀ * mulInvariantExp (I := I) (G := G) (t₀ • e Y) := by
    simpa only [lieExp_eq_mulInvariantExp, map_smul] using heq.self_of_nhds
  have hcurve_eq : (fun t : ℝ ↦ lieExp (I := I) (X t)) =ᶠ[𝓝 t₀]
      (fun g : G ↦ lieExp (I := I) X₀ * g) ∘
        fun t : ℝ ↦ mulInvariantExp (I := I) (G := G) (t • e Y) := by
    refine heq.mono fun t ht ↦ ?_
    simpa only [Function.comp_apply, lieExp_eq_mulInvariantExp, map_smul] using ht
  have hline_md := hasMFDerivAt_mulInvariantExp_smul (I := I) (G := G) (e Y) t₀
  have hmul_md := (mdifferentiableAt_mul_left (I := I) (a := lieExp (I := I) X₀)
    (b := mulInvariantExp (I := I) (G := G) (t₀ • e Y))).hasMFDerivAt
  have hrhs_md : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ lieExp (I := I) (X t)) t₀
      ((tangentSpaceCast I (lieExp (I := I) X₀ * mulInvariantExp (I := I) (G := G) (t₀ • e Y))
          (lieExp (I := I) (X t₀))).toContinuousLinearMap.comp
        ((mfderiv I I (lieExp (I := I) X₀ * ·)
          (mulInvariantExp (I := I) (G := G) (t₀ • e Y))).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight
              (mulInvariantVectorField (e Y)
                (mulInvariantExp (I := I) (G := G) (t₀ • e Y)))))) := by
    have hcomp := (hmul_md.comp t₀ hline_md).congr_of_eventuallyEq hcurve_eq
    simpa only [Function.comp_apply, lieExp_eq_mulInvariantExp, map_smul] using hcomp
  have h1 := DFunLike.congr_fun (hasMFDerivAt_unique hlhs_md hrhs_md) (1 : ℝ)
  have h2 : mfderiv 𝓘(ℝ, 𝔤) I (lieExp (I := I) (G := G)) (X t₀)
      ((1 : ℝ) • (NormedSpace.fromTangentSpace (𝕜 := ℝ) (X t₀)).symm v) =
      tangentSpaceCast I
        (lieExp (I := I) X₀ * mulInvariantExp (I := I) (G := G) (t₀ • e Y))
        (lieExp (I := I) (X t₀))
        (mfderiv I I (lieExp (I := I) X₀ * ·) (mulInvariantExp (I := I) (G := G) (t₀ • e Y))
          ((1 : ℝ) • mulInvariantVectorField (e Y)
            (mulInvariantExp (I := I) (G := G) (t₀ • e Y)))) := h1
  simp only [one_smul] at h2
  rw [LeftInvariantDerivation.mfderiv_lieExp_apply] at h2
  have h1' : mulInvariantVectorField
      (e (oneSubExpNegDivSelf ℝ
        (LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ 𝔤 (X t₀))) v))
      (lieExp (I := I) (X t₀)) =
      mulInvariantVectorField (e Y) (lieExp (I := I) (X t₀)) := by
    rw [h2, mfderiv_mul_left_mulInvariantVectorField, ← hval_eq]
    rfl
  apply e.injective
  have htr := congrArg (mfderiv I I ((lieExp (I := I) (X t₀))⁻¹ * ·) (lieExp (I := I) (X t₀))) h1'
  simp only [TauCeti.mfderiv_inv_mul_mulInvariantVectorField] at htr
  exact htr

/-- **Local Baker–Campbell–Hausdorff ODE Compatibility**:
Given a finite-dimensional real Lie group `G`, a finite-dimensional real normed algebra `R`, and a
Lie algebra homomorphism `ρ : LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R` (where `R` carries the
commutator Lie bracket), there is a neighborhood `W` of `0` in `LeftInvariantDerivation I G` such
that for all `X, Y ∈ W`,
`NormedSpace.exp (ρ (lieLog (lieExp X * lieExp Y))) = NormedSpace.exp (ρ X) * NormedSpace.exp (ρ Y)`
and `lieExp (lieLog (lieExp X * lieExp Y)) = lieExp X * lieExp Y`. -/
theorem local_bch_compatible_of_lieRep
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    (ρ : let _ : LieRing R := LieRing.ofAssociativeRing
      let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
      LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
    ∃ W ∈ 𝓝 (0 : LeftInvariantDerivation I G),
      ∀ X ∈ W, ∀ Y ∈ W,
        NormedSpace.exp (ρ (lieLog (I := I) (lieExp X * lieExp Y))) =
          NormedSpace.exp (ρ X) * NormedSpace.exp (ρ Y) ∧
        lieExp (I := I) (lieLog (I := I) (lieExp X * lieExp Y)) = lieExp X * lieExp Y := by
  let _ : LieRing R := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  dsimp only
  let D : R → (R →L[ℝ] R) := TauCeti.Lie.banachDexpFactor
  have hD_an : AnalyticAt ℝ D 0 := by
    have hD_eq : D = oneSubExpNegDivSelf ℝ ∘ (TauCeti.Lie.continuousCommutator ℝ : R → R →L[ℝ] R) :=
      funext fun x ↦ TauCeti.Lie.banachDexpFactor_eq_oneSubExpNegDivSelf x
    rw [hD_eq]
    exact (analyticAt_oneSubExpNegDivSelf (0 : R →L[ℝ] R)).comp_of_eq
      ((TauCeti.Lie.continuousCommutator ℝ : R →L[ℝ] R →L[ℝ] R).analyticAt 0) (by simp)
  have hD0_unit : IsUnit (D 0) := by
    rw [show D 0 = 1 from TauCeti.Lie.banachDexpFactor_zero]; exact isUnit_one
  obtain ⟨K₀, s_lip, hs_lip_nhds, hlip₀⟩ :=
    ((contDiffAt_ringInverse ℝ hD0_unit.unit).comp 0
      (hD_an.contDiffAt.of_le (by norm_cast))).exists_lipschitzOnWith
  have hlog2 : {w : R | ‖TauCeti.Lie.continuousCommutator ℝ w‖ < Real.log 2} ∈ 𝓝 (0 : R) :=
    (isOpen_lt (TauCeti.Lie.continuousCommutator ℝ).continuous.norm continuous_const).mem_nhds
      (by simp [Real.log_pos one_lt_two])
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hs_lip_nhds hlog2) (NormedSpace.eventually_log_exp R))
  let 𝔤 := LeftInvariantDerivation I G
  have hball_r0 : ∀ᶠ w : R in 𝓝 0, ‖w‖ < r₀ :=
    Filter.Eventually.mono (Metric.ball_mem_nhds (0 : R) hr₀_pos) fun w hw ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hw
  have hG_bch_nhds : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0),
      ContDiffAt ℝ 1 (fun q : 𝔤 × 𝔤 ↦ lieLog (I := I) (lieExp q.1 * lieExp q.2)) p ∧
      lieExp (I := I) (lieLog (I := I) (lieExp p.1 * lieExp p.2)) = lieExp p.1 * lieExp p.2 ∧
      ‖ρ (lieLog (I := I) (lieExp p.1 * lieExp p.2))‖ < r₀ := by
    have hcd_ev : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0),
        ContDiffAt ℝ 1 (fun q : 𝔤 × 𝔤 ↦ lieLog (I := I) (lieExp q.1 * lieExp q.2)) p :=
      ((TauCeti.contDiffAt_lieLocalBCH_representative (I := I) (G := G)).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    have hexp_ev : ∀ᶠ p : 𝔤 × 𝔤 in 𝓝 (0, 0),
        lieExp (I := I) (lieLog (I := I) (lieExp p.1 * lieExp p.2)) = lieExp p.1 * lieExp p.2 := by
      have h := TauCeti.lieLocalBCH_map_lieExp (I := I) (G := G)
      rwa [TauCeti.lieLocalBCH_def, Filter.Germ.map_coe, Filter.Germ.coe_eq] at h
    have hρ_tend : Tendsto (fun p : 𝔤 × 𝔤 ↦ ρ (lieLog (I := I) (lieExp p.1 * lieExp p.2)))
        (𝓝 (0, 0)) (𝓝 0) := by
      have hB := TauCeti.lieLocalBCH_tendsto (I := I) (G := G)
      rw [TauCeti.lieLocalBCH_def, Filter.Germ.coe_tendsto] at hB
      have hC : Tendsto (fun p : 𝔤 × 𝔤 ↦ ρ (lieLog (I := I) (lieExp p.1 * lieExp p.2)))
          (𝓝 (0, 0)) (𝓝 (ρ 0)) :=
        ((ρ.toLinearMap.continuous_of_finiteDimensional).tendsto 0).comp hB
      simpa only [map_zero] using hC
    exact hcd_ev.and (hexp_ev.and (hρ_tend.eventually hball_r0))
  have hR_bch_nhds : ∀ᶠ p : R × R in 𝓝 (0, 0),
      ContDiffAt ℝ 1 (fun q : R × R ↦
        NormedSpace.log (NormedSpace.exp q.1 * NormedSpace.exp q.2)) p ∧
      NormedSpace.exp (NormedSpace.log (NormedSpace.exp p.1 * NormedSpace.exp p.2)) =
        NormedSpace.exp p.1 * NormedSpace.exp p.2 ∧
      ‖NormedSpace.log (NormedSpace.exp p.1 * NormedSpace.exp p.2)‖ < r₀ := by
    have hcd_ev : ∀ᶠ p : R × R in 𝓝 (0, 0),
        ContDiffAt ℝ 1 (fun q : R × R ↦
          NormedSpace.log (NormedSpace.exp q.1 * NormedSpace.exp q.2)) p :=
      (((NormedSpace.analyticAt_localBCH_representative R ℝ).contDiffAt).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    have hexp_ev : ∀ᶠ p : R × R in 𝓝 (0, 0),
        NormedSpace.exp (NormedSpace.log (NormedSpace.exp p.1 * NormedSpace.exp p.2)) =
          NormedSpace.exp p.1 * NormedSpace.exp p.2 := by
      have h := NormedSpace.localBCH_map_exp R
      rwa [NormedSpace.localBCH_def, Filter.Germ.map_coe, Filter.Germ.coe_eq] at h
    have htend : Tendsto (fun p : R × R ↦
        NormedSpace.log (NormedSpace.exp p.1 * NormedSpace.exp p.2)) (𝓝 (0, 0)) (𝓝 0) := by
      have h := NormedSpace.localBCH_tendsto (A := R)
      rwa [NormedSpace.localBCH_def, Filter.Germ.coe_tendsto] at h
    exact hcd_ev.and (hexp_ev.and (htend.eventually hball_r0))
  have hρ_tend0 : Tendsto (ρ : 𝔤 → R) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (ρ : 𝔤 → R) (𝓝 0) (𝓝 (ρ 0)) :=
      (ρ.toLinearMap.continuous_of_finiteDimensional).tendsto 0
    simpa only [map_zero] using h
  have hρ_prod : Tendsto (Prod.map ρ ρ) (𝓝 ((0, 0) : 𝔤 × 𝔤)) (𝓝 (0, 0)) := by
    rw [nhds_prod_eq, nhds_prod_eq]; exact hρ_tend0.prodMap hρ_tend0
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hG_bch_nhds (hρ_prod.eventually hR_bch_nhds))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    Metric.mem_nhds_iff.mp (eventually_lieLog_lieExp (I := I) (G := G))
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.mp (hρ_tend0.eventually hball_r0)
  let r : ℝ := min (min r₁ r₂) r₃
  refine ⟨Metric.ball (0 : 𝔤) r, Metric.ball_mem_nhds 0 (lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos),
    fun X hX Y hY ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hX hY
  have hXtY_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (X, t • Y) ∈ Metric.ball ((0, 0) : 𝔤 × 𝔤) r₁ := fun t ht ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hXr1 : ‖X‖ < r₁ := lt_of_lt_of_le hX ((min_le_left _ _).trans (min_le_left _ _))
    have hYr1 : ‖Y‖ < r₁ := lt_of_lt_of_le hY ((min_le_left _ _).trans (min_le_left _ _))
    exact ⟨hXr1, by nlinarith [norm_nonneg Y, ht.2]⟩
  have hXY_G := (hr₁_sub (hXtY_mem 1 ⟨zero_le_one, le_rfl⟩)).1
  have hXY_R := (hr₁_sub (hXtY_mem 1 ⟨zero_le_one, le_rfl⟩)).2
  let γ : ℝ → 𝔤 := fun t ↦ lieLog (I := I) (lieExp X * lieExp (t • Y))
  let u : ℝ → R := fun t ↦ ρ (γ t)
  let v : ℝ → R := fun t ↦ NormedSpace.log (NormedSpace.exp (ρ X) * NormedSpace.exp (t • ρ Y))
  let F : R → R := fun w ↦ Ring.inverse (D w) (ρ Y)
  have hF_lip : LipschitzOnWith (K₀ * ‖ρ Y‖₊) F (Metric.ball (0 : R) r₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    have hlip := hlip₀.dist_le_mul w₁ (hr₀_sub hw₁).1.1 w₂ (hr₀_sub hw₂).1.1
    change dist (Ring.inverse (D w₁)) (Ring.inverse (D w₂)) ≤ (K₀ : ℝ) * dist w₁ w₂ at hlip
    dsimp only [F]; rw [dist_eq_norm, ← sub_apply]
    calc ‖(Ring.inverse (D w₁) - Ring.inverse (D w₂)) (ρ Y)‖
        ≤ ‖Ring.inverse (D w₁) - Ring.inverse (D w₂)‖ * ‖ρ Y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = dist (Ring.inverse (D w₁)) (Ring.inverse (D w₂)) * ‖ρ Y‖ := by rw [dist_eq_norm]
      _ ≤ ((K₀ : ℝ) * dist w₁ w₂) * ‖ρ Y‖ := by gcongr
      _ = ((K₀ * ‖ρ Y‖₊ : ℝ≥0) : ℝ) * dist w₁ w₂ := by push_cast; ring
  have hopen_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((fun s : ℝ ↦ (X, s • Y)) ⁻¹' Metric.ball ((0, 0) : 𝔤 × 𝔤) r₁) ∈ 𝓝 t := fun t ht ↦
    (Metric.isOpen_ball.preimage
      (continuous_const.prodMk (continuous_id.smul continuous_const))).mem_nhds (hXtY_mem t ht)
  have hinv_cancel : ∀ w ∈ Metric.ball (0 : R) r₀, ∀ y : R,
      Ring.inverse (D w) (D w y) = y := fun w hw y ↦ by
    have hunit : IsUnit (D w) := by
      simpa only [D, TauCeti.Lie.banachDexpFactor_eq_oneSubExpNegDivSelf] using
        isUnit_oneSubExpNegDivSelf (hr₀_sub hw).1.2
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hunit, one_apply_eq_self]
  have hu_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt u (F (u t)) t ∧ u t ∈ Metric.ball (0 : R) r₀ := by
    intro t ht
    have hpair := hr₁_sub (hXtY_mem t ht)
    have hu_ball : u t ∈ Metric.ball (0 : R) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hpair.1.2.2
    refine ⟨?_, hu_ball⟩
    have hγd := ((hpair.1.1.comp t
      (contDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const))).differentiableAt
      (by simp)).hasDerivAt
    have hev : (fun s : ℝ ↦ lieExp (I := I) (γ s)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ lieExp (I := I) X * lieExp (I := I) (s • Y) :=
      Filter.Eventually.mono (hopen_t t ht) fun s hs ↦ (hr₁_sub hs).1.2.1
    have hρDγ := congrArg ρ (oneSubExpNegDivSelf_ad_deriv_eq hγd hev)
    rw [map_oneSubExpNegDivSelf_ad ρ] at hρDγ
    have hsol : ρ (deriv γ t) = F (u t) := by
      change D (u t) (ρ (deriv γ t)) = ρ Y at hρDγ
      have h := congrArg (fun x : R ↦ Ring.inverse (D (u t)) x) hρDγ
      dsimp only [F]; rwa [hinv_cancel (u t) hu_ball] at h
    rw [← hsol]
    exact ρ.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγd
  have hv_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt v (F (v t)) t ∧ v t ∈ Metric.ball (0 : R) r₀ := by
    intro t ht
    have hpair := hr₁_sub (hXtY_mem t ht)
    have hv_ball : v t ∈ Metric.ball (0 : R) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa only [v, Prod.map_apply, map_smul] using hpair.2.2.2
    refine ⟨?_, hv_ball⟩
    have hcd : ContDiffAt ℝ 1 (fun q : R × R ↦
        NormedSpace.log (NormedSpace.exp q.1 * NormedSpace.exp q.2)) (ρ X, t • ρ Y) := by
      simpa only [Prod.map_apply, map_smul] using hpair.2.1
    have hvd := ((hcd.comp t
      (contDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const))).differentiableAt
      (by simp)).hasDerivAt
    have hev : (fun s : ℝ ↦ NormedSpace.exp (v s)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ NormedSpace.exp (ρ X) * NormedSpace.exp (s • ρ Y) :=
      Filter.Eventually.mono (hopen_t t ht) fun s hs ↦ by
        simpa only [v, Prod.map_apply, map_smul] using (hr₁_sub hs).2.2.1
    have hlhs : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (v s))
        (NormedSpace.exp (v t) * D (v t) (deriv v t)) t := by
      have h1 := (TauCeti.hasFDerivAt_exp (v t)).comp_hasDerivAt t hvd
      rwa [TauCeti.Lie.expFDeriv_eq_exp_mul_banachDexpFactor] at h1
    have hrhs : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (ρ X) * NormedSpace.exp (s • ρ Y))
        (NormedSpace.exp (ρ X) * (NormedSpace.exp (t • ρ Y) * ρ Y)) t :=
      (hasDerivAt_exp_smul_const (ρ Y) t).const_mul (NormedSpace.exp (ρ X))
    have hder_eq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
    have hev_t : NormedSpace.exp (v t) = NormedSpace.exp (ρ X) * NormedSpace.exp (t • ρ Y) :=
      hev.self_of_nhds
    rw [← mul_assoc, ← hev_t] at hder_eq
    have hcancel := congrArg (NormedSpace.exp (-v t) * ·) hder_eq
    simp only [← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl (v t)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero, one_mul] at hcancel
    have hsol : deriv v t = F (v t) := by
      have h := congrArg (fun x : R ↦ Ring.inverse (D (v t)) x) hcancel
      exact (hinv_cancel (v t) hv_ball (deriv v t)).symm.trans h
    change HasDerivAt v (deriv v t) t at hvd
    rwa [hsol] at hvd
  have huv0 : u 0 = v 0 := by
    have hlogG : lieLog (I := I) (lieExp X) = X := hr₂_sub (by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hX ((min_le_left _ _).trans (min_le_right _ _)))
    have hρX_ball : ρ X ∈ Metric.ball (0 : R) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hr₃_sub (by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hX (min_le_right _ _))
    have hlogR : NormedSpace.log (NormedSpace.exp (ρ X)) = ρ X := (hr₀_sub hρX_ball).2
    simp only [u, v, γ, zero_smul, lieExp_zero, mul_one, NormedSpace.exp_zero, hlogG, hlogR]
  have huv1 := ODE_solution_unique_of_mem_Icc_right (a := (0 : ℝ)) (b := 1)
    (v := fun _ w ↦ F w) (s := fun _ ↦ Metric.ball (0 : R) r₀) (fun _ _ ↦ hF_lip)
    (HasDerivAt.continuousOn fun t ht ↦ (hu_ode t ht).1)
    (fun t ht ↦ (hu_ode t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt)
    (fun t ht ↦ (hu_ode t ⟨ht.1, ht.2.le⟩).2)
    (HasDerivAt.continuousOn fun t ht ↦ (hv_ode t ht).1)
    (fun t ht ↦ (hv_ode t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt)
    (fun t ht ↦ (hv_ode t ⟨ht.1, ht.2.le⟩).2) huv0 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  simp only [u, v, γ, one_smul] at huv1
  refine ⟨?_, by simpa using hXY_G.2.1⟩
  rw [huv1]; simpa only [Prod.map_apply, one_smul] using hXY_R.2.1

end LocalBCHODE

/-! ### Part 3: Core Existence Engine, Uniqueness on $\mathrm{Fr}_n^\xi$, and Surjectivity -/

section ExistenceAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

private theorem evalBanachXi_frToXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ}
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (b : Fin n → R) (hb : ∀ j, ‖b j‖ ≤ ξ) (z : frLie n) :
    let _ : LieRing R := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
    evalBanachXi b hb (frToXi n ξ hξ z).1 = FreeLieAlgebra.lift ℝ b z := by
  let _ : LieRing R := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
  dsimp only
  let ψ₁ : frLie n →ₗ⁅ℝ⁆ R :=
    { toFun := fun u ↦ FreeAlgebra.lift ℝ b (frToAfr n u)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      map_lie' := fun {x y} ↦ by
        rw [frToAfr_lie, map_sub, map_mul, map_mul, LieRing.of_associative_ring_bracket] }
  have heq : ψ₁ = FreeLieAlgebra.lift ℝ b := FreeLieAlgebra.hom_ext fun j ↦ by
    change FreeAlgebra.lift ℝ b (frToAfr n (FreeLieAlgebra.of ℝ j)) =
      FreeLieAlgebra.lift ℝ b (FreeLieAlgebra.of ℝ j)
    rw [frToAfr_of, omegaAfr_def, FreeAlgebra.lift_ι_apply, FreeLieAlgebra.lift_of_apply]
  rw [val_frToXi, ← AlgHom.comp_apply, evalBanachXi_afrToXi]
  exact congrArg (fun f : frLie n →ₗ⁅ℝ⁆ R ↦ f z) heq

private theorem exists_piXi_of_faithful_lieRep {n : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    (ρ : let _ : LieRing R := LieRing.ofAssociativeRing
      let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
      LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R)
    (hρ : Function.Injective ρ)
    (X : Fin n → LeftInvariantDerivation I G) (hX : ∀ j, ‖ρ (X j)‖ ≤ ξ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
    ∃ πXi : frXi n ξ hξ → LeftInvariantDerivation I G,
      Continuous πXi ∧
      (∀ z : frXi n ξ hξ, ρ (πXi z) = evalBanachXi (fun j ↦ ρ (X j)) hX z.1) ∧
      (∀ u : frLie n, πXi (frToXi n ξ hξ u) = FreeLieAlgebra.lift ℝ X u) := by
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  let _ : LieRing R := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  dsimp only
  let 𝔤 := LeftInvariantDerivation I G
  let Θ : AfrXi n ξ hξ →ₐ[ℝ] R := evalBanachXi (fun j ↦ ρ (X j)) hX
  have hΘ_cont : Continuous Θ := continuous_evalBanachXi (fun j ↦ ρ (X j)) hX
  let S : Submodule ℝ R := LinearMap.range ρ.toLinearMap
  have hcomp_lift : ρ.comp (FreeLieAlgebra.lift ℝ X) = FreeLieAlgebra.lift ℝ (fun j ↦ ρ (X j)) :=
    FreeLieAlgebra.hom_ext fun j ↦ by simp
  have hΘ_mem_S : ∀ z : frXi n ξ hξ, Θ z.1 ∈ S := fun z ↦ by
    have hcl : IsClosed ((fun w : frXi n ξ hξ ↦ Θ w.1) ⁻¹' (S : Set R)) :=
      (Submodule.isClosed_of_finiteDimensional S).preimage (hΘ_cont.comp continuous_subtype_val)
    have hsub : Set.range (frToXi n ξ hξ) ⊆ (fun w : frXi n ξ hξ ↦ Θ w.1) ⁻¹' (S : Set R) := by
      rintro _ ⟨u, rfl⟩
      rw [Set.mem_preimage, evalBanachXi_frToXi]
      exact ⟨FreeLieAlgebra.lift ℝ X u, congrArg (fun f : frLie n →ₗ⁅ℝ⁆ R ↦ f u) hcomp_lift⟩
    have huniv : (fun w : frXi n ξ hξ ↦ Θ w.1) ⁻¹' (S : Set R) = Set.univ := by
      rw [← Set.univ_subset_iff, ← (denseRange_frToXi n ξ hξ).closure_eq]
      exact closure_minimal hsub hcl
    exact (Set.ext_iff.mp huniv z).mpr (Set.mem_univ z)
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let eρ : 𝔤 ≃ₗ[ℝ] S := LinearEquiv.ofInjective ρ.toLinearMap hρ
  let eρ_cont : S ≃L[ℝ] 𝔤 := eρ.symm.toContinuousLinearEquiv
  let πXi : frXi n ξ hξ → 𝔤 := fun z ↦ eρ_cont ⟨Θ z.1, hΘ_mem_S z⟩
  have hρ_πXi : ∀ z : frXi n ξ hξ, ρ (πXi z) = Θ z.1 := fun z ↦
    congrArg Subtype.val (eρ.apply_symm_apply ⟨Θ z.1, hΘ_mem_S z⟩)
  refine ⟨πXi, ?_, hρ_πXi, fun u ↦ hρ ?_⟩
  · exact eρ_cont.continuous.comp (Continuous.subtype_mk (hΘ_cont.comp continuous_subtype_val) _)
  · rw [hρ_πXi, evalBanachXi_frToXi]
    exact (congrArg (fun f : frLie n →ₗ⁅ℝ⁆ R ↦ f u) hcomp_lift).symm

private noncomputable def logSafeXi (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) (g : FrXi n ξ hξ) :
    frXi n ξ hξ :=
  if hg : ‖g.1 - 1‖ < 1 then logXi g hg else 0

private theorem logSafeXi_one (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) : logSafeXi n ξ hξ 1 = 0 := by
  have hexp0 : expXi n ξ hξ 0 = 1 := by
    apply Subtype.ext; apply AfrXi.ext
    rw [val_expXi, ZeroMemClass.coe_zero, NormedSpace.exp_zero, FrXi.coe_one]
  have hlt : ‖(1 : FrXi n ξ hξ).1 - 1‖ < 1 := by simp [FrXi.coe_one]
  dsimp [logSafeXi]; rw [dite_eq_left hlt]
  have h := logXi_expXi (0 : frXi n ξ hξ) (by simpa only [hexp0] using hlt)
  simpa only [hexp0] using h

private theorem continuousAt_logSafeXi_one (n : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    ContinuousAt (logSafeXi n ξ hξ) (1 : FrXi n ξ hξ) := by
  have heq : (fun g : FrXi n ξ hξ ↦ (logSafeXi n ξ hξ g : AfrXi n ξ hξ)) =ᶠ[𝓝 1]
      fun g ↦ NormedSpace.log g.1 := by
    filter_upwards [Metric.ball_mem_nhds (1 : FrXi n ξ hξ) zero_lt_one] with g hg
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, FrXi.coe_one] at hg
    dsimp [logSafeXi]; rw [dite_eq_left hg]; apply AfrXi.ext
    have hlog_val : (NormedSpace.log g.1).val = seriesLog g.1.val := by
      have hg2 : g.1.val ∈ FrCompleteSet n := mem_FrXiSet.mp g.2
      have hy0 : (g.1 - 1).val ∈ AfrCompletePos n := by
        rw [mem_AfrCompletePos, AfrXi.val_sub, coeff_sub, AfrXi.val_one, coeff_one_one,
          coeff_one_of_mem_FrCompleteSet hg2, sub_self]
      have hsum := NormedSpace.logSeries_summable_of_norm_lt_one ℝ (AfrXi n ξ hξ) hg
      have hhas : HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (g.1 - 1) ^ (m + 1))
          (NormedSpace.log g.1) := by
        have hlog : NormedSpace.log g.1 =
            ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • (g.1 - 1) ^ n := by
          simpa using congrFun (NormedSpace.log_eq_tsum ℝ (𝔸 := AfrXi n ξ hξ)) g.1
        rw [hlog]
        have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦
          ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • (g.1 - 1) ^ n)).mpr hsum.hasSum
        simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, zero_smul, sub_zero] at hshift
        refine hshift.congr_fun fun m ↦ ?_
        have hpow : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by
          rw [add_assoc, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
        simp [hpow, Nat.cast_add, Nat.cast_one]
      have hmap := hhas.map (AfrXi.toAfrComplete n ξ hξ).toAddMonoidHom
        (AfrXi.continuous_toAfrComplete n ξ hξ)
      have hmap' : HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) • (g.1 - 1).val ^ (m + 1))
          (NormedSpace.log g.1).val := by
        convert hmap using 1
        · funext m; simp [AfrXi.toAfrComplete_apply]
        · simp [AfrXi.toAfrComplete_apply]
      have h1g : 1 + (g.1 - 1).val = g.1.val := by simp
      rw [← h1g]; exact hmap'.unique (hasSum_seriesLog_one_add hy0)
    rw [hlog_val]
    have hmem : (logXi g hg).1.val ∈ AfrCompletePos n :=
      frComplete_le_AfrCompletePos (mem_frXi_iff.mp (logXi g hg).2)
    have hexp_val : seriesExp (logXi g hg).1.val = g.1.val := by
      have h := congrArg (fun x : FrXi n ξ hξ ↦ x.1.val) (expXi_logXi g hg)
      rwa [val_expXi, val_exp_eq_seriesExp hmem] at h
    rw [← hexp_val, seriesLog_seriesExp hmem]
  have hlog_cont : ContinuousAt (fun g : FrXi n ξ hξ ↦ NormedSpace.log g.1) (1 : FrXi n ξ hξ) :=
    (NormedSpace.analyticAt_log_one ℝ (AfrXi n ξ hξ)).continuousAt.comp_of_eq
      continuous_subtype_val.continuousAt FrXi.coe_one
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  exact hlog_cont.congr heq.symm

/-- **Core Existence Engine (`exists_hom_FrXi_of_faithful_lieRep`)**:
Given a finite-dimensional real Lie group `G`, elements `X₁, …, Xₙ ∈ Lie(G)`, a faithful
finite-dimensional real representation `ρ : Lie(G) →ₗ⁅ℝ⁆ R` into a finite-dimensional real normed
algebra `R`, and `ξ > 0` with `‖ρ (X j)‖ ≤ ξ` for all `j`, there exists a continuous homomorphism
`F : FrXi n ξ hξ →ₜ* G` such that `F (expXi (frToXi z)) = lieExp (FreeLieAlgebra.lift ℝ X z)`
for all `z : frLie n`. -/
theorem exists_hom_FrXi_of_faithful_lieRep {n : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    (ρ : let _ : LieRing R := LieRing.ofAssociativeRing
      let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
      LeftInvariantDerivation I G →ₗ⁅ℝ⁆ R)
    (hρ : Function.Injective ρ)
    (X : Fin n → LeftInvariantDerivation I G) (hX : ∀ j, ‖ρ (X j)‖ ≤ ξ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    ∃ F : FrXi n ξ hξ →ₜ* G,
      ∀ z : frLie n,
        F (expXi n ξ hξ (frToXi n ξ hξ z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z) := by
  let _ : LieRing R := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ R := LieAlgebra.ofAssociativeAlgebra
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation I G) := FiniteDimensional.completeSpace ℝ _
  let _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  dsimp only
  let 𝔤 := LeftInvariantDerivation I G
  let Θ : AfrXi n ξ hξ →ₐ[ℝ] R := evalBanachXi (fun j ↦ ρ (X j)) hX
  obtain ⟨πXi, hπXi_cont, hρ_πXi, hπXi_frToXi⟩ :=
    exists_piXi_of_faithful_lieRep (I := I) (G := G) hξ ρ hρ X hX
  have hπXi_zero : πXi 0 = 0 := by apply hρ; rw [hρ_πXi, map_zero]; exact map_zero Θ
  let φ : FrXi n ξ hξ → G := fun g ↦ lieExp (I := I) (πXi (logSafeXi n ξ hξ g))
  have hexp0 : expXi n ξ hξ 0 = 1 := by
    apply Subtype.ext; apply AfrXi.ext
    rw [val_expXi, ZeroMemClass.coe_zero, NormedSpace.exp_zero, FrXi.coe_one]
  have hφ1 : φ 1 = 1 := by simp [φ, logSafeXi_one, hπXi_zero]
  have hφ_cont : ContinuousAt φ 1 :=
    ((contMDiff_lieExp (I := I) (G := G)).continuous.continuousAt).comp
      (hπXi_cont.continuousAt.comp (continuousAt_logSafeXi_one n ξ hξ))
  obtain ⟨W_G, hW_G_nhds, hW_G⟩ := local_bch_compatible_of_lieRep (I := I) (G := G) ρ
  obtain ⟨U_exp, hU_exp_nhds, hU_exp_inj⟩ : ∃ U ∈ 𝓝 (0 : R), Set.InjOn NormedSpace.exp U := by
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.mem_nhds_iff.mp (NormedSpace.eventually_log_exp R)
    exact ⟨U, hU_open.mem_nhds h0U, fun a ha b hb hab ↦ by rw [← hU_sub ha, ← hU_sub hb, hab]⟩
  have hπ_tend : Tendsto (fun g : FrXi n ξ hξ ↦ πXi (logSafeXi n ξ hξ g)) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_def, logSafeXi_one, hπXi_zero] using
      (hπXi_cont.continuousAt.comp (continuousAt_logSafeXi_one n ξ hξ)).tendsto
  have hρπ_tend : Tendsto (fun g : FrXi n ξ hξ ↦ ρ (πXi (logSafeXi n ξ hξ g))) (𝓝 1) (𝓝 0) := by
    have h : Tendsto (fun g : FrXi n ξ hξ ↦ ρ (πXi (logSafeXi n ξ hξ g))) (𝓝 1) (𝓝 (ρ 0)) :=
      ((ρ.toLinearMap.continuous_of_finiteDimensional).tendsto 0).comp hπ_tend
    simpa only [map_zero] using h
  have hBCH_tend : Tendsto (fun p : FrXi n ξ hξ × FrXi n ξ hξ ↦
      ρ (lieLog (I := I) (lieExp (πXi (logSafeXi n ξ hξ p.1)) *
        lieExp (πXi (logSafeXi n ξ hξ p.2))))) (𝓝 (1, 1)) (𝓝 0) := by
    have hB := TauCeti.lieLocalBCH_tendsto (I := I) (G := G)
    rw [TauCeti.lieLocalBCH_def, Filter.Germ.coe_tendsto] at hB
    have h1 : Tendsto (fun p : 𝔤 × 𝔤 ↦ ρ (lieLog (I := I) (lieExp p.1 * lieExp p.2)))
        (𝓝 (0, 0)) (𝓝 (ρ 0)) :=
      ((ρ.toLinearMap.continuous_of_finiteDimensional).tendsto 0).comp hB
    rw [map_zero] at h1
    have h2 : Tendsto (fun p : FrXi n ξ hξ × FrXi n ξ hξ ↦
        (πXi (logSafeXi n ξ hξ p.1), πXi (logSafeXi n ξ hξ p.2))) (𝓝 (1, 1)) (𝓝 (0, 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]; exact hπ_tend.prodMap hπ_tend
    exact h1.comp h2
  have hmul_tend : Tendsto (fun p : FrXi n ξ hξ × FrXi n ξ hξ ↦ p.1 * p.2) (𝓝 (1, 1)) (𝓝 1) := by
    simpa using (continuous_mul (M := FrXi n ξ hξ)).tendsto (1, 1)
  have hball1 : ∀ᶠ g : FrXi n ξ hξ in 𝓝 1, ‖g.1 - 1‖ < 1 :=
    Filter.Eventually.mono (Metric.ball_mem_nhds (1 : FrXi n ξ hξ) zero_lt_one) fun g hg ↦ by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, FrXi.coe_one] using hg
  have hnhds_pair : ∀ᶠ p : FrXi n ξ hξ × FrXi n ξ hξ in 𝓝 (1, 1),
      ‖(p.1 * p.2).1 - 1‖ < 1 ∧ ρ (πXi (logSafeXi n ξ hξ (p.1 * p.2))) ∈ U_exp ∧
      ρ (lieLog (I := I) (lieExp (πXi (logSafeXi n ξ hξ p.1)) *
        lieExp (πXi (logSafeXi n ξ hξ p.2)))) ∈ U_exp :=
    (hmul_tend.eventually hball1).and
      (((hρπ_tend.comp hmul_tend).eventually hU_exp_nhds).and (hBCH_tend.eventually hU_exp_nhds))
  rw [nhds_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hnhds_pair
  obtain ⟨A₁, hA₁, A₂, hA₂, hAsub⟩ := hnhds_pair
  obtain ⟨V₀, hV₀sub, hV₀open, hV₀1⟩ := _root_.mem_nhds_iff.mp <|
    Filter.inter_mem (Filter.inter_mem hA₁ hA₂)
      (hball1.and ((hπ_tend.eventually hW_G_nhds).and (hρπ_tend.eventually hU_exp_nhds)))
  let V : Set (FrXi n ξ hξ) := V₀ ∩ Inv.inv ⁻¹' V₀
  have hφ_mul : ∀ x ∈ V, ∀ y ∈ V, φ (x * y) = φ x * φ y := fun x hx y hy ↦ by
    have hx' := hV₀sub hx.1; have hy' := hV₀sub hy.1
    have hxy := hAsub (Set.mk_mem_prod hx'.1.1 hy'.1.2)
    have hlog_exp : ∀ z : FrXi n ξ hξ, ‖z.1 - 1‖ < 1 → expXi n ξ hξ (logSafeXi n ξ hξ z) = z :=
      fun z hz ↦ by dsimp [logSafeXi]; rw [dite_eq_left hz]; exact expXi_logXi z hz
    have hR_eq : NormedSpace.exp (ρ (πXi (logSafeXi n ξ hξ (x * y)))) = NormedSpace.exp
        (ρ (lieLog (I := I) (lieExp (πXi (logSafeXi n ξ hξ x)) *
          lieExp (πXi (logSafeXi n ξ hξ y))))) := by
      have h1 : NormedSpace.exp (ρ (πXi (logSafeXi n ξ hξ (x * y)))) = Θ (x * y).1 := by
        rw [hρ_πXi, ← evalBanachXi_expXi, hlog_exp (x * y) hxy.1]
      have h2 : NormedSpace.exp (ρ (πXi (logSafeXi n ξ hξ x))) = Θ x.1 := by
        rw [hρ_πXi, ← evalBanachXi_expXi, hlog_exp x hx'.2.1]
      have h3 : NormedSpace.exp (ρ (πXi (logSafeXi n ξ hξ y))) = Θ y.1 := by
        rw [hρ_πXi, ← evalBanachXi_expXi, hlog_exp y hy'.2.1]
      rw [h1, (hW_G _ hx'.2.2.1 _ hy'.2.2.1).1, h2, h3, FrXi.coe_mul, map_mul]
    dsimp only [φ]
    rw [hρ (hU_exp_inj hxy.2.1 hxy.2.2 hR_eq)]
    exact (hW_G _ hx'.2.2.1 _ hy'.2.2.1).2
  obtain ⟨F, hF_loc⟩ := extend_local_hom_FrXi (hV₀open.inter (hV₀open.preimage continuous_inv))
    ⟨hV₀1, by simpa using hV₀1⟩ (fun x hx ↦ ⟨hx.2, by simpa using hx.1⟩) hφ_cont hφ1 hφ_mul
  refine ⟨F, fun z ↦ ?_⟩
  have hF_exp : ∀ w : frXi n ξ hξ, F (expXi n ξ hξ w) = lieExp (I := I) (πXi w) := fun w ↦ by
    have hscale_tend : Tendsto (fun m : ℕ ↦ expXi n ξ hξ (((m : ℝ)⁻¹) • w)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ)⁻¹) • w) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w
      simpa only [Function.comp_def, hexp0] using ((continuous_expXi n ξ hξ).tendsto 0).comp h0
    obtain ⟨m, hm_loc, hm_ball, hm_pos⟩ := ((hscale_tend.eventually hF_loc).and
      ((hscale_tend.eventually (Metric.ball_mem_nhds (1 : FrXi n ξ hξ) zero_lt_one)).and
        (Filter.eventually_gt_atTop 0))).exists
    have hpow_fr : (expXi n ξ hξ (((m : ℝ)⁻¹) • w)) ^ m = expXi n ξ hξ w := by
      have hpow_alg : ∀ k : ℕ, (expXi n ξ hξ (((m : ℝ)⁻¹) • w) ^ k).1 =
          NormedSpace.exp ((k : ℝ) • (((m : ℝ)⁻¹) • w.1)) := fun k ↦ by
        induction k with
        | zero => simp [FrXi.coe_one]
        | succ k ih =>
          rw [pow_succ, FrXi.coe_mul, ih, val_expXi, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          exact (NormedSpace.exp_add_of_commute
            ((Commute.refl (((m : ℝ)⁻¹) • w.1)).smul_left (k : ℝ))).symm
      apply Subtype.ext
      rw [hpow_alg m, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), one_smul,
        val_expXi]
    rw [Subtype.dist_eq, dist_eq_norm, FrXi.coe_one] at hm_ball
    have hlog_eq : logSafeXi n ξ hξ (expXi n ξ hξ (((m : ℝ)⁻¹) • w)) = ((m : ℝ)⁻¹) • w := by
      dsimp [logSafeXi]; rw [dite_eq_left hm_ball]; exact logXi_expXi _ hm_ball
    have hπ_smul : πXi (((m : ℝ)⁻¹) • w) = ((m : ℝ)⁻¹) • πXi w := by
      apply hρ; rw [hρ_πXi, map_smul, hρ_πXi]; exact map_smul Θ ((m : ℝ)⁻¹) w.1
    rw [← hpow_fr, map_pow, hm_loc]
    dsimp only [φ]
    rw [hlog_eq, hπ_smul, lieExp_inv_natCast_smul_pow _ hm_pos.ne']
  rw [hF_exp (frToXi n ξ hξ z), hπXi_frToXi z]

/-- **Theorem 2.11(b) (`th`, `main.tex:1371-1373`)**:
A continuous homomorphism $\Pi : \mathrm{Fr}_n^\xi \to G$ into a finite-dimensional real Lie group
satisfying $\Pi(\exp(z)) = \mathrm{Exp}(\pi(z))$ for all $z \in \mathfrak{fr}_n$ is unique. -/
theorem unique_hom_FrXi {n : ℕ} {ξ : ℝ} {hξ : 0 < ξ}
    (X : Fin n → LeftInvariantDerivation I G)
    {F₁ F₂ : FrXi n ξ hξ →ₜ* G}
    (h₁ : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
      ∀ z : frLie n,
        F₁ (expXi n ξ hξ (frToXi n ξ hξ z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z))
    (h₂ : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
      ∀ z : frLie n,
        F₂ (expXi n ξ hξ (frToXi n ξ hξ z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z)) :
    F₁ = F₂ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have hExp : ∀ w : frXi n ξ hξ, F₁ (expXi n ξ hξ w) = F₂ (expXi n ξ hξ w) := congrFun <|
    (denseRange_frToXi n ξ hξ).equalizer (F₁.continuous.comp (continuous_expXi n ξ hξ))
      (F₂.continuous.comp (continuous_expXi n ξ hξ)) (funext fun z ↦ (h₁ z).trans (h₂ z).symm)
  have hsub : Subgroup.closure (Set.range (expXi n ξ hξ)) ≤
      MonoidHom.eqLocus F₁.toMonoidHom F₂.toMonoidHom := by
    rw [Subgroup.closure_le]; rintro _ ⟨w, rfl⟩; exact hExp w
  rw [subgroup_closure_range_expXi_eq_top n ξ hξ, top_le_iff] at hsub
  ext g; exact (hsub ▸ Subgroup.mem_top g : g ∈ MonoidHom.eqLocus F₁.toMonoidHom F₂.toMonoidHom)

/-- **Surjectivity from Surjective Lie-Algebra Lift (`main.tex:1339-1340, 1357-1358`)**:
If $G$ is connected, $\pi = \mathrm{lift}(X) : \mathfrak{fr}_n \to \mathfrak{g}$ is surjective, and
a group homomorphism $F : \Gamma \to G$ satisfies $F(e(z)) = \mathrm{Exp}(\pi(z))$ for all
$z \in \mathfrak{fr}_n$, then $F$ is surjective. -/
theorem surjective_of_surjective_lift [ConnectedSpace G] {n : ℕ}
    {Γ : Type*} [Group Γ] (e : frLie n → Γ)
    (X : Fin n → LeftInvariantDerivation I G)
    (hsurj : Function.Surjective (FreeLieAlgebra.lift ℝ X))
    (F : Γ →* G)
    (hF : let _ : T2Space G := I.t2Space_of_lieGroup ∞
      let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
      ∀ z : frLie n, F (e z) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z)) :
    Function.Surjective F := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have htop : Subgroup.closure (Set.range (lieExp (I := I) (G := G))) ≤ F.range := by
    rw [Subgroup.closure_le]; rintro _ ⟨Y, rfl⟩; obtain ⟨z, rfl⟩ := hsurj Y; exact ⟨e z, hF z⟩
  rw [TauCeti.closure_range_lieExp_eq_top (I := I) (G := G), top_le_iff] at htop
  intro g; exact (htop ▸ Subgroup.mem_top g : g ∈ F.range)

end ExistenceAndUniqueness

/-! ### Part 4: Linear Lie Groups — Lemma 2.12 (`l:th`, `main.tex:1400-1508`) -/

section LinearLieGroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

theorem toFrXi_expInfty_frToInfty {n : ℕ} (ξ : ℝ) (hξ : 0 < ξ) (u : frLie n) :
    FrInfty.toFrXi ξ hξ (expInfty n (frToInfty n u)) = expXi n ξ hξ (frToXi n ξ hξ u) := by
  apply Subtype.ext; apply AfrXi.ext
  rw [FrInfty.coe_toFrXi, AfrInfty.val_toAfrXi, val_val_expInfty, val_frToInfty, val_afrToInfty,
    val_expXi,
    val_exp_eq_seriesExp (frComplete_le_AfrCompletePos (mem_frXi_iff.mp (frToXi n ξ hξ u).2)),
    val_frToXi, val_afrToXi]

private theorem lieMap_injective_of_injective
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    {f : G →ₜ* G'} (hf : Function.Injective f) :
    Function.Injective (ContinuousMonoidHom.lieMap (I := I) (I' := I') f) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : T2Space G' := I'.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : BoundarylessManifold I' G' := ContMDiffMul.boundarylessManifold
  rw [injective_iff_map_eq_zero]
  intro X hX
  have hline : ∀ t : ℝ, lieExp (I := I) (t • X) = 1 := fun t ↦ hf <| by
    rw [ContinuousMonoidHom.map_lieExp (I := I) (I' := I'), map_smul, hX, smul_zero, lieExp_zero,
      map_one]
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), lieLog (I := I) (lieExp (t • X)) = t • X :=
    ((by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const X :
      Tendsto (fun t : ℝ ↦ t • X) (𝓝 0) (𝓝 0))).eventually (eventually_lieLog_lieExp (I := I))
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), t • X = 0 := Filter.Eventually.mono h1 fun t ht ↦ by
    rw [← ht, hline t, lieLog_one]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h0
  exact (smul_eq_zero.mp (hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith))).resolve_left
    (half_pos hε).ne'

/-- **Lemma 2.12 (`l:th`, `main.tex:1400-1508`), Banach-Lie group $\mathrm{Fr}_n^\xi$ part**:
Let $G$ be a connected finite-dimensional real Lie group admitting a faithful continuous
finite-dimensional representation $R : G \to \mathrm{GL}(V)$, and let $X_1, \dots, X_n \in
\mathfrak{g}$. Then there exists $\xi > 0$ and a unique continuous homomorphism
$\Pi : \mathrm{Fr}_n^\xi \to G$ satisfying $\Pi(\exp(z)) = \mathrm{Exp}(\pi(z))$ for all
$z \in \mathfrak{fr}_n$. Moreover, if $X_1, \dots, X_n$ generate $\mathfrak{g}$, then $\Pi$ is
surjective.

This proof follows Neretin's direct operator-algebra construction (`main.tex:1440-1493`). -/
theorem lemma_2_12_FrXi [ConnectedSpace G] {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : G →ₜ* (V →L[ℝ] V)ˣ) (hR : Function.Injective R)
    (X : Fin n → LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    ∃ (ξ : ℝ) (hξ : 0 < ξ),
      (∃! F : FrXi n ξ hξ →ₜ* G,
        ∀ z : frLie n,
          F (expXi n ξ hξ (frToXi n ξ hξ z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z)) ∧
      (Function.Surjective (FreeLieAlgebra.lift ℝ X) →
        ∀ F : FrXi n ξ hξ →ₜ* G,
          (∀ z : frLie n,
            F (expXi n ξ hξ (frToXi n ξ hξ z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z)) →
          Function.Surjective F) := by
  let _ : LieRing (V →L[ℝ] V) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (V →L[ℝ] V) := LieAlgebra.ofAssociativeAlgebra
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (V →L[ℝ] V) := FiniteDimensional.completeSpace ℝ _
  dsimp only
  let 𝔤 := LeftInvariantDerivation I G
  let ρ : 𝔤 →ₗ⁅ℝ⁆ (V →L[ℝ] V) :=
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).toLieHom.comp
      (ContinuousMonoidHom.lieMap (I := I) (I' := 𝓘(ℝ, V →L[ℝ] V)) R)
  have hρ_inj : Function.Injective ρ :=
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).injective.comp
      (lieMap_injective_of_injective hR)
  have hR_exp : ∀ Y : 𝔤, (R (lieExp (I := I) Y) : V →L[ℝ] V) = NormedSpace.exp (ρ Y) := fun Y ↦ by
    have h2 := congrArg Units.val
      (ContinuousMonoidHom.map_lieExp (I := I) (I' := 𝓘(ℝ, V →L[ℝ] V)) R Y)
    rw [lieExp_eq_expUnit, TauCeti.expUnit_coe] at h2
    simpa only [ρ, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      TauCeti.Lie.unitsLieAlgebraLieEquiv_apply] using h2
  let ξ : ℝ := (∑ j : Fin n, ‖ρ (X j)‖) + 1
  have hξ : 0 < ξ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  have hbound : ∀ j : Fin n, ‖ρ (X j)‖ ≤ ξ := fun j ↦ le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun i _ ↦ norm_nonneg (ρ (X i))) (Finset.mem_univ j)) zero_le_one
  let Θ : AfrXi n ξ hξ →ₐ[ℝ] (V →L[ℝ] V) := evalBanachXi (fun j ↦ ρ (X j)) hbound
  obtain ⟨πXi, hπXi_cont, hρ_πXi, hπXi_frToXi⟩ :=
    exists_piXi_of_faithful_lieRep (I := I) (G := G) hξ ρ hρ_inj X hbound
  let K : Subgroup (FrXi n ξ hξ) :=
    { carrier := {g | ∃ x : G, (R x : V →L[ℝ] V) = Θ g.1}
      mul_mem' := by rintro a b ⟨x, hx⟩ ⟨y, hy⟩; exact ⟨x * y, by
        rw [map_mul, Units.val_mul, hx, hy, FrXi.coe_mul, map_mul]⟩
      one_mem' := ⟨1, by simp [FrXi.coe_one]⟩
      inv_mem' := by
        rintro a ⟨x, hx⟩; refine ⟨x⁻¹, ?_⟩
        have h1 : Θ (a⁻¹).1 * Θ a.1 = 1 := by
          rw [← map_mul, ← FrXi.coe_mul, inv_mul_cancel, FrXi.coe_one, map_one]
        have h3 : Θ (a⁻¹).1 = Θ (a⁻¹).1 * (Θ a.1 * (R x⁻¹ : V →L[ℝ] V)) := by
          rw [← hx, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mul_one]
        rw [← mul_assoc, h1, one_mul] at h3; exact h3.symm }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← subgroup_closure_range_expXi_eq_top n ξ hξ, Subgroup.closure_le]
    rintro _ ⟨w, rfl⟩; exact ⟨lieExp (I := I) (πXi w), by rw [hR_exp, hρ_πXi, evalBanachXi_expXi]⟩
  choose Ffun hFfun using fun g : FrXi n ξ hξ ↦ (hK_top ▸ Subgroup.mem_top g : g ∈ K)
  have hR_val_inj : Function.Injective (fun x : G ↦ (R x : V →L[ℝ] V)) :=
    Units.val_injective.comp hR
  let Fhom : FrXi n ξ hξ →* G :=
    { toFun := Ffun
      map_one' := hR_val_inj (by
        dsimp only; rw [hFfun, map_one, Units.val_one, FrXi.coe_one, map_one])
      map_mul' := fun a b ↦ hR_val_inj (by
        dsimp only; rw [hFfun, map_mul, Units.val_mul, hFfun, hFfun, FrXi.coe_mul, map_mul]) }
  have hloc : Fhom =ᶠ[𝓝 (1 : FrXi n ξ hξ)] fun g ↦ lieExp (I := I) (πXi (logSafeXi n ξ hξ g)) := by
    filter_upwards [Metric.ball_mem_nhds (1 : FrXi n ξ hξ) zero_lt_one] with g hg
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, FrXi.coe_one] at hg
    apply hR_val_inj; dsimp only [Fhom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hFfun, hR_exp, hρ_πXi, ← evalBanachXi_expXi]
    dsimp [logSafeXi]; rw [dite_eq_left hg, expXi_logXi g hg]
  let F : FrXi n ξ hξ →ₜ* G := ⟨Fhom, continuous_of_continuousAt_one Fhom
    ((((contMDiff_lieExp (I := I) (G := G)).continuous.continuousAt).comp
      (hπXi_cont.continuousAt.comp (continuousAt_logSafeXi_one n ξ hξ))).congr hloc.symm)⟩
  have hF_eq : ∀ z : frLie n,
      F (expXi n ξ hξ (frToXi n ξ hξ z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z) := fun z ↦ by
    apply hR_val_inj
    have hFapp : (R (F (expXi n ξ hξ (frToXi n ξ hξ z))) : V →L[ℝ] V) =
        Θ (expXi n ξ hξ (frToXi n ξ hξ z)).1 := hFfun (expXi n ξ hξ (frToXi n ξ hξ z))
    change (R (F (expXi n ξ hξ (frToXi n ξ hξ z))) : V →L[ℝ] V) =
      (R (lieExp (I := I) (FreeLieAlgebra.lift ℝ X z)) : V →L[ℝ] V)
    rw [hFapp, evalBanachXi_expXi, hR_exp, ← hπXi_frToXi z, hρ_πXi]
  exact ⟨ξ, hξ, ⟨F, hF_eq, fun F' hF' ↦ unique_hom_FrXi X hF' hF_eq⟩, fun hsurj F' hF' ↦
    surjective_of_surjective_lift (fun z ↦ expXi n ξ hξ (frToXi n ξ hξ z)) X hsurj
      F'.toMonoidHom hF'⟩

/-- **Lemma 2.12 (`l:th`, `main.tex:1499-1508`), Fréchet-Lie group $\mathrm{Fr}_n^\infty$ part**
(existence and surjectivity; uniqueness on $\mathrm{Fr}_n^\infty$ follows from Proposition 2.7):
Let $G$ be a connected linear finite-dimensional real Lie group and $X_1, \dots, X_n \in
\mathfrak{g}$. Restricting the $\mathrm{Fr}_n^\xi$-homomorphism produces a continuous homomorphism
$\Pi : \mathrm{Fr}_n^\infty \to G$ with $\Pi(\exp(z)) = \mathrm{Exp}(\pi(z))$ for all
$z \in \mathfrak{fr}_n$, which is surjective whenever $X_1, \dots, X_n$ generate $\mathfrak{g}$. -/
theorem lemma_2_12_FrInfty_exists [ConnectedSpace G] {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : G →ₜ* (V →L[ℝ] V)ˣ) (hR : Function.Injective R)
    (X : Fin n → LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    ∃ F : FrInfty n →ₜ* G,
      (∀ z : frLie n,
        F (expInfty n (frToInfty n z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z)) ∧
      (Function.Surjective (FreeLieAlgebra.lift ℝ X) → Function.Surjective F) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  dsimp only
  obtain ⟨ξ, hξ, ⟨Fξ, hFξ, _⟩, _⟩ := lemma_2_12_FrXi (I := I) R hR X
  let F : FrInfty n →ₜ* G := Fξ.comp (FrInfty.toFrXi ξ hξ)
  have hF : ∀ z : frLie n,
      F (expInfty n (frToInfty n z)) = lieExp (I := I) (FreeLieAlgebra.lift ℝ X z) := fun z ↦ by
    change Fξ (FrInfty.toFrXi ξ hξ (expInfty n (frToInfty n z))) = _
    rw [toFrXi_expInfty_frToInfty, hFξ]
  exact ⟨F, hF, fun hsurj ↦
    surjective_of_surjective_lift (fun z ↦ expInfty n (frToInfty n z)) X hsurj F.toMonoidHom hF⟩

end LinearLieGroups

end Papers.arxiv_2411_11184
