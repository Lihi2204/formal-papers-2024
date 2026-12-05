module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07073.InversePolyModule
public import TauCeti.Algebra.Module.Submodule.Superfluous
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Order.Atoms
public import Mathlib.Data.ENat.Basic

/-!
# Couniform Dimension, Hollow Modules, Bass Modules, and Right Perfect Rings

This module formalizes the couniform dimension (dual Goldie dimension) background from Section 4
(`\label{couniformdimension}`) of Sebastián Higuera and Armando Reyes, *Uniform and couniform
dimensions of inverse polynomial modules over skew Ore polynomials*, `arXiv:2408.07073` (`math.RA`).

## Main declarations

- `Papers.«arxiv-2408.07073».HasCouniformSurj`, `Papers.«arxiv-2408.07073».couniformDim`:
  couniform dimension ${\rm corank}(M_R)$ in $\mathbb{N}\cup\{\infty\}$ (Definition 4.1,
  `\label{DefinitionCouniform}`).
- `Papers.«arxiv-2408.07073».IsHollowModule`,
  `Papers.«arxiv-2408.07073».isHollowModule_iff_sup_ne_top`,
  `Papers.«arxiv-2408.07073».isHollowModule_iff_couniformDim_eq_one`: hollow right $R$-modules
  and their characterization as modules of couniform dimension $1$.
- `Papers.«arxiv-2408.07073».couniformDim_quotient_le`,
  `Papers.«arxiv-2408.07073».couniformDim_quotient_eq_of_isSuperfluous`,
  `Papers.«arxiv-2408.07073».isSuperfluous_of_couniformDim_quotient_eq`,
  `Papers.«arxiv-2408.07073».couniformDim_dfinsupp`: behavior of couniform dimension under
  quotients, superfluous kernels, and finite direct sums (Proposition 4.2 (a),
  `\label{proposition1.3couniform}`).
- `Papers.«arxiv-2408.07073».couniformDim_lt_top_iff`,
  `Papers.«arxiv-2408.07073».couniformDim_lt_top_iff_exists_hollow`: characterization of finite
  couniform dimension via superfluous kernels onto finite direct sums of hollow modules
  (Proposition 4.2 (b), `\label{Proposition1.5Couniform}`).
- `Papers.«arxiv-2408.07073».IsBassModule`, `Papers.«arxiv-2408.07073».IsRightPerfectRing`,
  `Papers.«arxiv-2408.07073».IsRightPerfectRing.isBassModule`: right Bass modules, right perfect
  rings via left $T$-nilpotence of $J(R)$ and semisimplicity of $R/J(R)$, and Bass's theorem
  that every right module over a right perfect ring is a right Bass module.

## Source correspondence

- Definition 4.1 (`\label{DefinitionCouniform}`): `HasCouniformSurj`, `couniformDim`,
  `couniformDim_subsingleton`.
- Hollow modules: `IsHollowModule`, `isHollowModule_iff_sup_ne_top`,
  `isHollowModule_iff_couniformDim_eq_one`.
- Proposition 4.2 (a) (`\label{proposition1.3couniform}`): `couniformDim_quotient_le`,
  `couniformDim_quotient_eq_of_isSuperfluous`, `isSuperfluous_of_couniformDim_quotient_eq`,
  `couniformDim_dfinsupp`.
- Proposition 4.2 (b) (`\label{Proposition1.5Couniform}`): `couniformDim_lt_top_iff`,
  `couniformDim_lt_top_iff_exists_hollow`.
- Bass modules & right perfect rings: `IsBassModule`, `IsRightPerfectRing`,
  `IsRightPerfectRing.isBassModule`.
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite

universe u v w

section CouniformDim

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private def dfinsuppFunEquiv {ι : Type*} [Fintype ι] (Q : ι → Type v)
    [∀ i, AddCommGroup (Q i)] [∀ i, Module Rᵐᵒᵖ (Q i)] :
    (Π₀ i : ι, Q i) ≃ₗ[Rᵐᵒᵖ] (∀ i : ι, Q i) where
  __ := DFinsupp.equivFunOnFintype
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private def dfinsuppSingle {ι : Type*} [DecidableEq ι] (Q : ι → Type v)
    [∀ i, AddCommGroup (Q i)] [∀ i, Module Rᵐᵒᵖ (Q i)] (i : ι) :
    Q i →ₗ[Rᵐᵒᵖ] (Π₀ j : ι, Q j) :=
  DFinsupp.lsingle i

/-! ### Definition 4.1: Couniform dimension -/

variable (R M)
/-- A right `R`-module `M` admits a `k`-fold couniform surjection if there exist `k` proper
submodules `K_0, ..., K_{k-1}` of `M` and a surjective right `R`-linear map
`M →ₗ[Rᵐᵒᵖ] Π₀ i : Fin k, M ⧸ K i`. -/
def HasCouniformSurj (k : ℕ) : Prop :=
  ∃ (K : Fin k → Submodule Rᵐᵒᵖ M), (∀ i, K i ≠ ⊤) ∧
    ∃ φ : M →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin k, M ⧸ K i), Function.Surjective φ
variable {R M}

/-- `HasCouniformSurj R M k` holds iff `M` surjects onto a finite direct sum of `k` arbitrary
nonzero right `R`-modules (Definition 4.1, `\label{DefinitionCouniform}`). -/
theorem hasCouniformSurj_iff_exists_dfinsupp {k : ℕ} :
    HasCouniformSurj R M k ↔
      ∃ (Q : Fin k → Type v) (_ : ∀ i, AddCommGroup (Q i)) (_ : ∀ i, Module Rᵐᵒᵖ (Q i)),
        (∀ i, Nontrivial (Q i)) ∧
          ∃ φ : M →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin k, Q i), Function.Surjective φ := by
  constructor
  · rintro ⟨K, hK, φ, hφ⟩
    exact ⟨fun i ↦ M ⧸ K i, inferInstance, inferInstance,
      fun i ↦ Submodule.Quotient.nontrivial_iff.mpr (hK i), φ, hφ⟩
  · rintro ⟨Q, _, _, hQ, φ, hφ⟩
    have hψ : ∀ i : Fin k, Function.Surjective ((DFinsupp.lapply i).comp φ) := by
      intro i q
      obtain ⟨m, hm⟩ := hφ (DFinsupp.single i q)
      exact ⟨m, by simp [hm]⟩
    refine ⟨fun i ↦ LinearMap.ker ((DFinsupp.lapply i).comp φ), fun i htop ↦ ?_, ?_⟩
    · dsimp only at htop
      have := hQ i
      obtain ⟨q, hq⟩ := exists_ne (0 : Q i)
      obtain ⟨m, hm⟩ := hψ i q
      have hm' : m ∈ LinearMap.ker ((DFinsupp.lapply i).comp φ) := by rw [htop]; trivial
      rw [LinearMap.mem_ker] at hm'
      exact hq (hm.symm.trans hm')
    · let e : (Π₀ i : Fin k, M ⧸ LinearMap.ker ((DFinsupp.lapply i).comp φ)) ≃ₗ[Rᵐᵒᵖ]
          (Π₀ i : Fin k, Q i) :=
        DFinsupp.mapRange.linearEquiv
          (fun i ↦ ((DFinsupp.lapply i).comp φ).quotKerEquivOfSurjective (hψ i))
      exact ⟨e.symm.toLinearMap.comp φ, e.symm.surjective.comp hφ⟩

/-- Every right `R`-module admits a `0`-fold couniform surjection. -/
theorem HasCouniformSurj.zero : HasCouniformSurj R M 0 :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i, 0, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

private def dfinsuppReindex {m n : ℕ} (f : Fin m → Fin n) (Q : Fin n → Type v)
    [∀ j, AddCommGroup (Q j)] [∀ j, Module Rᵐᵒᵖ (Q j)] :
    (Π₀ j : Fin n, Q j) →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin m, Q (f i)) :=
  ((dfinsuppFunEquiv (R := R) _).symm.toLinearMap.comp
    ({ toFun := fun g i ↦ g (f i)
       map_add' := fun _ _ ↦ by ext; rfl
       map_smul' := fun _ _ ↦ by ext; simp } :
      (∀ j : Fin n, Q j) →ₗ[Rᵐᵒᵖ] (∀ i : Fin m, Q (f i)))).comp
    (dfinsuppFunEquiv (R := R) _).toLinearMap

private theorem dfinsuppReindex_surjective {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (Q : Fin n → Type v) [∀ j, AddCommGroup (Q j)] [∀ j, Module Rᵐᵒᵖ (Q j)] :
    Function.Surjective (dfinsuppReindex (R := R) f Q) := by
  classical
  intro y
  let g : ∀ j : Fin n, Q j := fun j ↦
    if hj : ∃ i : Fin m, f i = j then hj.choose_spec ▸ y hj.choose else 0
  refine ⟨(dfinsuppFunEquiv (R := R) _).symm g, ?_⟩
  apply (dfinsuppFunEquiv (R := R) _).injective
  ext i
  have hi : ∃ i' : Fin m, f i' = f i := ⟨i, rfl⟩
  have hrec : ∀ {i₁ i₂ : Fin m} (hp : f i₁ = f i₂), hp ▸ y i₁ = y i₂ := by
    intro i₁ i₂ hp
    obtain rfl := hf hp
    rfl
  change g (f i) = y i
  simp only [g, hi, ↓reduceDIte]
  exact hrec hi.choose_spec

/-- `HasCouniformSurj` is downward closed in `k`. -/
theorem HasCouniformSurj.mono {m n : ℕ} (h : HasCouniformSurj R M n) (hmn : m ≤ n) :
    HasCouniformSurj R M m := by
  obtain ⟨Q, _, _, hQ, φ, hφ⟩ := hasCouniformSurj_iff_exists_dfinsupp.mp h
  exact hasCouniformSurj_iff_exists_dfinsupp.mpr
    ⟨fun i ↦ Q (Fin.castLE hmn i), inferInstance, inferInstance, fun i ↦ hQ _,
      (dfinsuppReindex (R := R) (Fin.castLE hmn) Q).comp φ,
      (dfinsuppReindex_surjective (Fin.castLE_injective hmn) Q).comp hφ⟩

/-- Surjective images inherit `HasCouniformSurj`. -/
theorem HasCouniformSurj.of_surjective {M₂ : Type w} [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (f : M →ₗ[Rᵐᵒᵖ] M₂) (hf : Function.Surjective f) {k : ℕ} (h : HasCouniformSurj R M₂ k) :
    HasCouniformSurj R M k := by
  obtain ⟨K, hK, φ, hφ⟩ := h
  refine ⟨fun i ↦ (K i).comap f, fun i htop ↦ hK i ?_, ?_⟩
  · dsimp only at htop
    rw [← Submodule.map_comap_eq_of_surjective hf (K i), htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  · let e : (Π₀ i : Fin k, M ⧸ (K i).comap f) ≃ₗ[Rᵐᵒᵖ] (Π₀ i : Fin k, M₂ ⧸ K i) :=
      DFinsupp.mapRange.linearEquiv
        (fun i ↦
          (Submodule.quotEquivOfEq ((K i).comap f) (LinearMap.ker ((K i).mkQ.comp f))
            (by ext x; simp [LinearMap.mem_ker])).trans
            (((K i).mkQ.comp f).quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp hf)))
    exact ⟨e.symm.toLinearMap.comp (φ.comp f), e.symm.surjective.comp (hφ.comp hf)⟩

/-- A surjection with superfluous kernel preserves `HasCouniformSurj`. -/
theorem HasCouniformSurj.of_isSuperfluous_ker {M₂ : Type w} [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (f : M →ₗ[Rᵐᵒᵖ] M₂) (hf : Function.Surjective f)
    (hker : TauCeti.IsSuperfluous (LinearMap.ker f)) {k : ℕ} (h : HasCouniformSurj R M k) :
    HasCouniformSurj R M₂ k := by
  obtain ⟨Q, _, _, hQ, φ, hφ⟩ := hasCouniformSurj_iff_exists_dfinsupp.mp h
  let ψ : ∀ i : Fin k, M →ₗ[Rᵐᵒᵖ] Q i := fun i ↦ (DFinsupp.lapply i).comp φ
  let S : ∀ i : Fin k, Submodule Rᵐᵒᵖ (Q i) := fun i ↦ Submodule.map (ψ i) (LinearMap.ker f)
  have hQ' : ∀ i : Fin k, Nontrivial (Q i ⧸ S i) := by
    intro i
    have := hQ i
    exact Submodule.Quotient.nontrivial_iff.mpr (hker.map (ψ i)).ne_top
  let qmap : (Π₀ i : Fin k, Q i) →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin k, Q i ⧸ S i) :=
    DFinsupp.mapRange.linearMap (fun i ↦ (S i).mkQ)
  have hqmap : Function.Surjective qmap := by
    intro y
    choose x hx using fun i ↦ Submodule.mkQ_surjective (S i) (y i)
    refine ⟨(dfinsuppFunEquiv (R := R) _).symm x, ?_⟩
    ext i
    change (S i).mkQ (((dfinsuppFunEquiv (R := R) Q).symm x) i) = y i
    have hxi : ((dfinsuppFunEquiv (R := R) Q).symm x) i = x i :=
      congrFun ((dfinsuppFunEquiv (R := R) Q).apply_symm_apply x) i
    rw [hxi]
    exact hx i
  have hker_le : LinearMap.ker f ≤ LinearMap.ker (qmap.comp φ) := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext i
    simp only [LinearMap.comp_apply, qmap, DFinsupp.mapRange.linearMap_apply, DFinsupp.zero_apply,
      Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero (S i)).mpr (Submodule.mem_map_of_mem hx)
  let Φ : M₂ →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin k, Q i ⧸ S i) :=
    (Submodule.liftQ (LinearMap.ker f) (qmap.comp φ) hker_le).comp
      (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hΦ : Function.Surjective Φ := by
    intro y
    obtain ⟨m, hm⟩ := (hqmap.comp hφ) y
    refine ⟨f m, ?_⟩
    have h1 : (f.quotKerEquivOfSurjective hf).symm (f m) = Submodule.Quotient.mk m :=
      (f.quotKerEquivOfSurjective hf).injective (by simp)
    simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Submodule.liftQ_apply]
    exact hm
  have hψ₂ : ∀ i : Fin k, Function.Surjective ((DFinsupp.lapply i).comp Φ) := by
    intro i q
    obtain ⟨m₂, hm₂⟩ := hΦ (DFinsupp.single i q)
    exact ⟨m₂, by simp [hm₂]⟩
  refine ⟨fun i ↦ LinearMap.ker ((DFinsupp.lapply i).comp Φ), fun i htop ↦ ?_, ?_⟩
  · dsimp only at htop
    have := hQ' i
    obtain ⟨q, hq⟩ := exists_ne (0 : Q i ⧸ S i)
    obtain ⟨m₂, hm₂⟩ := hψ₂ i q
    have hm₂' : m₂ ∈ LinearMap.ker ((DFinsupp.lapply i).comp Φ) := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at hm₂'
    exact hq (hm₂.symm.trans hm₂')
  · let e : (Π₀ i : Fin k, M₂ ⧸ LinearMap.ker ((DFinsupp.lapply i).comp Φ)) ≃ₗ[Rᵐᵒᵖ]
        (Π₀ i : Fin k, Q i ⧸ S i) :=
      DFinsupp.mapRange.linearEquiv
        (fun i ↦ ((DFinsupp.lapply i).comp Φ).quotKerEquivOfSurjective (hψ₂ i))
    exact ⟨e.symm.toLinearMap.comp Φ, e.symm.surjective.comp hΦ⟩

variable (R M)
/-- The **couniform dimension** (or dual Goldie dimension) ${\rm corank}(M_R)$ of a right
`R`-module `M`, defined as the supremum in `ℕ∞` of all `k : ℕ` for which `M` surjects onto a
direct sum of `k` nonzero right `R`-modules (Definition 4.1, `\label{DefinitionCouniform}`). -/
noncomputable def couniformDim : ℕ∞ :=
  sSup { x : ℕ∞ | ∃ k : ℕ, HasCouniformSurj R M k ∧ (k : ℕ∞) = x }
variable {R M}

/-- `(n : ℕ∞) ≤ couniformDim R M` holds if and only if `HasCouniformSurj R M n`. -/
theorem natCast_le_couniformDim_iff {n : ℕ} :
    (n : ℕ∞) ≤ couniformDim R M ↔ HasCouniformSurj R M n := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ le_sSup ⟨n, hn, rfl⟩⟩
  by_contra hn
  cases n with
  | zero => exact hn HasCouniformSurj.zero
  | succ m =>
    have hub : couniformDim R M ≤ (m : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨k, hk, rfl⟩
      by_contra hlt
      rw [not_le, Nat.cast_lt] at hlt
      exact hn (hk.mono hlt)
    have hlt : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hle.trans hub
    rw [Nat.cast_le] at hlt
    omega

/-- `couniformDim R M = ⊤` iff `HasCouniformSurj R M n` holds for all `n : ℕ`. -/
theorem couniformDim_eq_top_iff :
    couniformDim R M = ⊤ ↔ ∀ n : ℕ, HasCouniformSurj R M n := by
  refine ⟨fun h n ↦ natCast_le_couniformDim_iff.mp (h ▸ le_top), fun h ↦ eq_top_iff.mpr ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) :=
    (natCast_le_couniformDim_iff.mpr (h (n + 1))).trans hn.symm.le
  rw [Nat.cast_le] at hle
  omega

/-- `couniformDim R M = (n : ℕ∞)` iff `HasCouniformSurj R M n` holds and
`HasCouniformSurj R M (n + 1)` fails. -/
theorem couniformDim_eq_natCast_iff {n : ℕ} :
    couniformDim R M = (n : ℕ∞) ↔ HasCouniformSurj R M n ∧ ¬ HasCouniformSurj R M (n + 1) := by
  rw [← natCast_le_couniformDim_iff, ← natCast_le_couniformDim_iff]
  constructor
  · intro h
    rw [h]
    refine ⟨le_rfl, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))
  · rintro ⟨hle, hnot⟩
    refine le_antisymm ?_ hle
    by_contra hgt
    rw [not_le] at hgt
    have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ couniformDim R M := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hgt
    exact hnot hsucc

/-- The zero module has couniform dimension `0` (Definition 4.1). -/
theorem couniformDim_subsingleton (hM : Subsingleton M) : couniformDim R M = 0 := by
  rw [← Nat.cast_zero, couniformDim_eq_natCast_iff]
  refine ⟨HasCouniformSurj.zero, ?_⟩
  rintro ⟨K, hK, _⟩
  exact hK 0 (Subsingleton.elim _ _)

private theorem hasCouniformSurj_one_of_nontrivial [Nontrivial M] : HasCouniformSurj R M 1 := by
  refine hasCouniformSurj_iff_exists_dfinsupp.mpr
    ⟨fun _ ↦ M, inferInstance, inferInstance, fun _ ↦ ‹Nontrivial M›,
      dfinsuppSingle (fun _ : Fin 1 ↦ M) 0, fun y ↦ ⟨y 0, ?_⟩⟩
  ext i
  fin_cases i
  simp [dfinsuppSingle]

/-- A right `R`-module has couniform dimension `0` iff it is trivial. -/
theorem couniformDim_eq_zero_iff : couniformDim R M = 0 ↔ Subsingleton M := by
  refine ⟨fun h0 ↦ ?_, couniformDim_subsingleton⟩
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  have hle : (1 : ℕ∞) ≤ 0 :=
    h0 ▸ (natCast_le_couniformDim_iff.mpr hasCouniformSurj_one_of_nontrivial)
  exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) hle

/-! ### Hollow modules -/

variable (R M)
/-- A right `R`-module `M` is **hollow** if it is nonzero and every proper submodule of `M` is
superfluous (Varadarajan 1979, Definition 1.10). -/
def IsHollowModule : Prop :=
  Nontrivial M ∧ ∀ N : Submodule Rᵐᵒᵖ M, N ≠ ⊤ → TauCeti.IsSuperfluous N
variable {R M}

/-- A right `R`-module `M` is hollow iff it is nonzero and the sum of any two proper submodules
remains proper (Annin 2005, Definition 1.4). -/
theorem isHollowModule_iff_sup_ne_top :
    IsHollowModule R M ↔
      Nontrivial M ∧ ∀ N₁ N₂ : Submodule Rᵐᵒᵖ M, N₁ ≠ ⊤ → N₂ ≠ ⊤ → N₁ ⊔ N₂ ≠ ⊤ := by
  refine ⟨fun ⟨hnt, h⟩ ↦ ⟨hnt, fun N₁ N₂ h1 h2 hsup ↦ h2 ((h N₁ h1).eq_top_of_sup_eq_top hsup)⟩,
    fun ⟨hnt, h⟩ ↦ ⟨hnt, fun N hN ↦ TauCeti.isSuperfluous_iff.mpr fun K hsup ↦
      by_contra fun hK ↦ h N K hN hK hsup⟩⟩

private abbrev fin2Mod (N₁ N₂ : Submodule Rᵐᵒᵖ M) : Fin 2 → Submodule Rᵐᵒᵖ M :=
  ![N₁, N₂]

private noncomputable def fin2SurjOfSupEqTop {N₁ N₂ : Submodule Rᵐᵒᵖ M} :
    M →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin 2, M ⧸ fin2Mod N₁ N₂ i) :=
  (dfinsuppSingle (fun i : Fin 2 ↦ M ⧸ fin2Mod N₁ N₂ i) 0).comp N₁.mkQ +
    (dfinsuppSingle (fun i : Fin 2 ↦ M ⧸ fin2Mod N₁ N₂ i) 1).comp N₂.mkQ

private theorem fin2SurjOfSupEqTop_surjective {N₁ N₂ : Submodule Rᵐᵒᵖ M} (hsup : N₁ ⊔ N₂ = ⊤) :
    Function.Surjective (fin2SurjOfSupEqTop (R := R) (N₁ := N₁) (N₂ := N₂)) := by
  intro y
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective N₁ (y 0)
  obtain ⟨b, hb⟩ := Submodule.mkQ_surjective N₂ (y 1)
  have hab : a - b ∈ N₁ ⊔ N₂ := by rw [hsup]; trivial
  rw [Submodule.mem_sup] at hab
  obtain ⟨n₁, hn₁, n₂, hn₂, hdiff⟩ := hab
  refine ⟨a - n₁, ?_⟩
  ext i
  fin_cases i
  · change N₁.mkQ (a - n₁) + 0 = y 0
    rw [add_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_sub,
      (Submodule.Quotient.mk_eq_zero N₁).mpr hn₁, sub_zero]
    exact ha
  · have hstep : a - n₁ = b + n₂ := by
      have h1 : a - b - n₁ = n₂ := sub_eq_of_eq_add' hdiff.symm
      calc a - n₁ = a - b - n₁ + b := by abel
        _ = n₂ + b := by rw [h1]
        _ = b + n₂ := add_comm _ _
    change 0 + N₂.mkQ (a - n₁) = y 1
    rw [zero_add, hstep, Submodule.mkQ_apply, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero N₂).mpr hn₂, add_zero]
    exact hb

/-- A right `R`-module `M` is hollow if and only if ${\rm corank}(M_R) = 1$
(Varadarajan 1979, Proposition 1.11). -/
theorem isHollowModule_iff_couniformDim_eq_one :
    IsHollowModule R M ↔ couniformDim R M = 1 := by
  rw [isHollowModule_iff_sup_ne_top, ← Nat.cast_one, couniformDim_eq_natCast_iff]
  constructor
  · rintro ⟨hnt, hsup⟩
    refine ⟨hasCouniformSurj_one_of_nontrivial, ?_⟩
    rintro ⟨K, hK, φ, hφ⟩
    let L₀ := LinearMap.ker ((DFinsupp.lapply (0 : Fin 2)).comp φ)
    let L₁ := LinearMap.ker ((DFinsupp.lapply (1 : Fin 2)).comp φ)
    have hL₀ : L₀ ≠ ⊤ := by
      intro htop
      have := Submodule.Quotient.nontrivial_iff.mpr (hK 0)
      obtain ⟨q, hq⟩ := exists_ne (0 : M ⧸ K 0)
      obtain ⟨m, hm⟩ := hφ (DFinsupp.single 0 q)
      have hm' : m ∈ L₀ := by rw [htop]; trivial
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hm, DFinsupp.lapply_apply,
        DFinsupp.single_eq_same] at hm'
      exact hq hm'
    have hL₁ : L₁ ≠ ⊤ := by
      intro htop
      have := Submodule.Quotient.nontrivial_iff.mpr (hK 1)
      obtain ⟨q, hq⟩ := exists_ne (0 : M ⧸ K 1)
      obtain ⟨m, hm⟩ := hφ (DFinsupp.single 1 q)
      have hm' : m ∈ L₁ := by rw [htop]; trivial
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hm, DFinsupp.lapply_apply,
        DFinsupp.single_eq_same] at hm'
      exact hq hm'
    refine hsup L₀ L₁ hL₀ hL₁ (eq_top_iff.mpr fun m _ ↦ ?_)
    obtain ⟨m₀, hm₀⟩ := hφ (DFinsupp.single 0 (φ m 0))
    have hm₀_mem : m₀ ∈ L₁ := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hm₀, DFinsupp.lapply_apply]
      simp
    have hsub_mem : m - m₀ ∈ L₀ := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, hm₀]
      simp
    have heq : (m - m₀) + m₀ = m := sub_add_cancel m m₀
    rw [← heq]
    exact Submodule.add_mem_sup hsub_mem hm₀_mem
  · rintro ⟨h1, hnot2⟩
    refine ⟨?_, fun N₁ N₂ hN₁ hN₂ hsup ↦ hnot2 ?_⟩
    · by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      obtain ⟨K, hK, _⟩ := h1
      exact hK 0 (Subsingleton.elim _ _)
    · refine ⟨fin2Mod N₁ N₂, fun i ↦ ?_, fin2SurjOfSupEqTop, fin2SurjOfSupEqTop_surjective hsup⟩
      fin_cases i
      · exact hN₁
      · exact hN₂

/-! ### Proposition 4.2 (a): Quotients, superfluous submodules, and finite direct sums -/

/-- Proposition 4.2 (a)(1) (`\label{proposition1.3couniform}`): if `N` is a submodule of `M`,
then ${\rm corank}((M/N)_R) \le {\rm corank}(M_R)$. -/
theorem couniformDim_quotient_le (N : Submodule Rᵐᵒᵖ M) :
    couniformDim R (M ⧸ N) ≤ couniformDim R M := by
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  exact natCast_le_couniformDim_iff.mpr (hk.of_surjective N.mkQ N.mkQ_surjective)

/-- Proposition 4.2 (a)(2), forward direction (`\label{proposition1.3couniform}`): if `N` is a
superfluous submodule of `M`, then ${\rm corank}(M_R) = {\rm corank}((M/N)_R)$. -/
theorem couniformDim_quotient_eq_of_isSuperfluous {N : Submodule Rᵐᵒᵖ M}
    (hN : TauCeti.IsSuperfluous N) :
    couniformDim R M = couniformDim R (M ⧸ N) := by
  refine le_antisymm ?_ (couniformDim_quotient_le N)
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  have hker : TauCeti.IsSuperfluous (LinearMap.ker N.mkQ) := by rwa [Submodule.ker_mkQ]
  exact natCast_le_couniformDim_iff.mpr (hk.of_isSuperfluous_ker N.mkQ N.mkQ_surjective hker)

private noncomputable def prodQuotientMap {X : Type w} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (N K : Submodule Rᵐᵒᵖ X) :
    X →ₗ[Rᵐᵒᵖ] (X ⧸ N) × (X ⧸ K) :=
  LinearMap.prod N.mkQ K.mkQ

private theorem prodQuotientMap_surjective {X : Type w} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    {N K : Submodule Rᵐᵒᵖ X} (hsup : N ⊔ K = ⊤) :
    Function.Surjective (prodQuotientMap N K) := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective N x
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective K y
  have hab : a - b ∈ N ⊔ K := by rw [hsup]; trivial
  rw [Submodule.mem_sup] at hab
  obtain ⟨n, hn, k, hk, hdiff⟩ := hab
  refine ⟨a - n, Prod.ext ?_ ?_⟩
  · simp [prodQuotientMap, (Submodule.Quotient.mk_eq_zero N).mpr hn]
  · have hstep : a - n = b + k := by
      have h1 : a - b - n = k := sub_eq_of_eq_add' hdiff.symm
      calc a - n = a - b - n + b := by abel
        _ = k + b := by rw [h1]
        _ = b + k := add_comm _ _
    simp [prodQuotientMap, hstep, (Submodule.Quotient.mk_eq_zero K).mpr hk]

private theorem equiv_retract_aux {α β : Type*} (e : α ≃ β) (P : β → Type v)
    (g : ∀ a : α, P (e a)) {b a : α} (hb : b = a) (he : e b = e a) :
    he ▸ g b = g a := by
  subst hb
  rfl

private theorem hasCouniformSurj_prod {M₁ : Type v} {M₂ : Type v}
    [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    {k₁ k₂ : ℕ} (h₁ : HasCouniformSurj R M₁ k₁) (h₂ : HasCouniformSurj R M₂ k₂) :
    HasCouniformSurj R (M₁ × M₂) (k₁ + k₂) := by
  obtain ⟨Q₁, _, _, hQ₁, φ₁, hφ₁⟩ := hasCouniformSurj_iff_exists_dfinsupp.mp h₁
  obtain ⟨Q₂, _, _, hQ₂, φ₂, hφ₂⟩ := hasCouniformSurj_iff_exists_dfinsupp.mp h₂
  let P : Fin k₁ ⊕ Fin k₂ → Type v := Sum.elim Q₁ Q₂
  let instAdd : ∀ s, AddCommGroup (P s) := fun s ↦ match s with
    | .inl i => ‹∀ i, AddCommGroup (Q₁ i)› i
    | .inr j => ‹∀ j, AddCommGroup (Q₂ j)› j
  let instMod : ∀ s, Module Rᵐᵒᵖ (P s) := fun s ↦ match s with
    | .inl i => ‹∀ i, Module Rᵐᵒᵖ (Q₁ i)› i
    | .inr j => ‹∀ j, Module Rᵐᵒᵖ (Q₂ j)› j
  let e : Fin (k₁ + k₂) ≃ Fin k₁ ⊕ Fin k₂ := finSumFinEquiv.symm
  let Q : Fin (k₁ + k₂) → Type v := fun l ↦ P (e l)
  let Φ₁ : ((Π₀ i : Fin k₁, Q₁ i) × (Π₀ j : Fin k₂, Q₂ j)) →ₗ[Rᵐᵒᵖ] (Π₀ s, P s) :=
    (dfinsuppFunEquiv (R := R) P).symm.toLinearMap.comp
      (({ toFun := fun p s ↦ match s with | .inl i => p.1 i | .inr j => p.2 j
          map_add' := fun _ _ ↦ by ext s; cases s <;> rfl
          map_smul' := fun _ _ ↦ by ext s; cases s <;> rfl } :
        ((∀ i, Q₁ i) × (∀ j, Q₂ j)) →ₗ[Rᵐᵒᵖ] (∀ s, P s)).comp
        (LinearEquiv.prodCongr (dfinsuppFunEquiv (R := R) Q₁)
          (dfinsuppFunEquiv (R := R) Q₂)).toLinearMap)
  have hΦ₁ : Function.Surjective Φ₁ := by
    intro y
    let f := dfinsuppFunEquiv (R := R) P y
    refine ⟨((dfinsuppFunEquiv (R := R) Q₁).symm (fun i ↦ f (.inl i)),
        (dfinsuppFunEquiv (R := R) Q₂).symm (fun j ↦ f (.inr j))),
      (dfinsuppFunEquiv (R := R) P).injective ?_⟩
    ext s
    cases s with
    | inl i =>
      exact congrFun
        (LinearEquiv.apply_symm_apply (dfinsuppFunEquiv (R := R) Q₁) (fun i ↦ f (.inl i))) i
    | inr j =>
      exact congrFun
        (LinearEquiv.apply_symm_apply (dfinsuppFunEquiv (R := R) Q₂) (fun j ↦ f (.inr j))) j
  let Φ₂ : (Π₀ s, P s) →ₗ[Rᵐᵒᵖ] (Π₀ l, Q l) :=
    (dfinsuppFunEquiv (R := R) Q).symm.toLinearMap.comp
      (({ toFun := fun f l ↦ f (e l)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl } : (∀ s, P s) →ₗ[Rᵐᵒᵖ] (∀ l, Q l)).comp
        (dfinsuppFunEquiv (R := R) P).toLinearMap)
  have hΦ₂ : Function.Surjective Φ₂ := by
    intro z
    let g := dfinsuppFunEquiv (R := R) Q z
    refine ⟨(dfinsuppFunEquiv (R := R) P).symm
      (fun s ↦ (e.apply_symm_apply s) ▸ g (e.symm s)),
      (dfinsuppFunEquiv (R := R) Q).injective ?_⟩
    ext l
    dsimp [Φ₂, g]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact equiv_retract_aux e P g (e.symm_apply_apply l) (e.apply_symm_apply (e l))
  refine hasCouniformSurj_iff_exists_dfinsupp.mpr
    ⟨Q, inferInstance, inferInstance,
      fun l ↦ match h : e l with
        | .inl i => by dsimp [Q, P]; rw [h]; exact hQ₁ i
        | .inr j => by dsimp [Q, P]; rw [h]; exact hQ₂ j,
      Φ₂.comp (Φ₁.comp (LinearMap.prodMap φ₁ φ₂)),
      hΦ₂.comp (hΦ₁.comp (hφ₁.prodMap hφ₂))⟩

/-- Proposition 4.2 (a)(2), converse direction (`\label{proposition1.3couniform}`): if
${\rm corank}(M_R) < \infty$ and ${\rm corank}(M_R) = {\rm corank}((M/N)_R)$, then `N` is a
superfluous submodule of `M`. -/
theorem isSuperfluous_of_couniformDim_quotient_eq {N : Submodule Rᵐᵒᵖ M}
    (hfin : couniformDim R M < ⊤) (heq : couniformDim R M = couniformDim R (M ⧸ N)) :
    TauCeti.IsSuperfluous N := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  have hn_eq : couniformDim R M = (n : ℕ∞) := hn.symm
  obtain ⟨_, hnot⟩ := couniformDim_eq_natCast_iff.mp hn_eq
  have hquot_n : HasCouniformSurj R (M ⧸ N) n :=
    natCast_le_couniformDim_iff.mp (by rw [← heq, hn_eq])
  refine TauCeti.isSuperfluous_iff.mpr fun K hsup ↦ ?_
  by_contra hK
  have := Submodule.Quotient.nontrivial_iff.mpr hK
  have hprod : HasCouniformSurj R ((M ⧸ N) × (M ⧸ K)) (n + 1) :=
    hasCouniformSurj_prod hquot_n hasCouniformSurj_one_of_nontrivial
  exact hnot (hprod.of_surjective (prodQuotientMap N K) (prodQuotientMap_surjective hsup))

private theorem IsHollowModule.of_surjective {M₂ : Type w} [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (hM : IsHollowModule R M) (f : M →ₗ[Rᵐᵒᵖ] M₂) (hf : Function.Surjective f)
    [Nontrivial M₂] : IsHollowModule R M₂ := by
  rw [isHollowModule_iff_sup_ne_top] at hM ⊢
  refine ⟨‹Nontrivial M₂›, fun A B hA hB hsup ↦ ?_⟩
  refine hM.2 (A.comap f) (B.comap f) ?_ ?_ ?_
  · intro htop
    apply hA
    rw [← Submodule.map_comap_eq_of_surjective hf A, htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  · intro htop
    apply hB
    rw [← Submodule.map_comap_eq_of_surjective hf B, htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  · rw [eq_top_iff]
    intro m _
    have hm : f m ∈ A ⊔ B := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at hm
    obtain ⟨a, ha, b, hb, hab⟩ := hm
    obtain ⟨x, hx⟩ := hf a
    have hmx : m - x ∈ B.comap f := by
      rw [Submodule.mem_comap, map_sub, hx]
      have : f m - a = b := sub_eq_of_eq_add' hab.symm
      rwa [this]
    have hsum : x + (m - x) = m := add_sub_cancel x m
    rw [← hsum]
    exact Submodule.add_mem_sup (by rwa [Submodule.mem_comap, hx]) hmx

private theorem IsHollowModule.exists_eq_top_of_iSup_eq_top (hM : IsHollowModule R M) :
    ∀ (n : ℕ) (I : Fin n → Submodule Rᵐᵒᵖ M), (⨆ j : Fin n, I j) = ⊤ → ∃ j : Fin n, I j = ⊤
  | 0, _, hsup => by
    exfalso
    have := hM.1
    have hbot : (⊤ : Submodule Rᵐᵒᵖ M) = ⊥ := by simpa using hsup.symm
    exact bot_ne_top hbot.symm
  | n + 1, I, hsup => by
    have hsplit : (⨆ a : Fin n, I a.castSucc) ⊔ I (Fin.last n) = ⊤ := by
      have heq : (⨆ a : Fin n, I a.castSucc) ⊔ I (Fin.last n) = ⨆ j : Fin (n + 1), I j := by
        refine le_antisymm
          (sup_le (iSup_le fun a ↦ le_iSup I a.castSucc) (le_iSup I (Fin.last n)))
          (iSup_le fun j ↦ Fin.lastCases le_sup_right
            (fun a ↦ le_trans (le_iSup (fun a ↦ I a.castSucc) a) le_sup_left) j)
      rwa [heq]
    by_cases hlast : I (Fin.last n) = ⊤
    · exact ⟨Fin.last n, hlast⟩
    · have hprev : (⨆ a : Fin n, I a.castSucc) = ⊤ := by
        by_contra hne
        exact ((isHollowModule_iff_sup_ne_top.mp hM).2 _ _ hne hlast) hsplit
      obtain ⟨a, ha⟩ := hM.exists_eq_top_of_iSup_eq_top n (fun a ↦ I a.castSucc) hprev
      exact ⟨a.castSucc, ha⟩

private def dfinsuppInitEmb {m : ℕ} (H : Fin (m + 1) → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module Rᵐᵒᵖ (H i)] :
    (Π₀ i : Fin m, H i.castSucc) →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin (m + 1), H i) :=
  ((dfinsuppFunEquiv (R := R) H).symm.toLinearMap.comp
    ({ toFun := fun f i ↦ Fin.lastCases (0 : H (Fin.last m)) f i
       map_add' := fun f g ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
       map_smul' := fun r f ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp } :
      (∀ i : Fin m, H i.castSucc) →ₗ[Rᵐᵒᵖ] (∀ i : Fin (m + 1), H i))).comp
    (dfinsuppFunEquiv (R := R) (fun i : Fin m ↦ H i.castSucc)).toLinearMap

private theorem couniformDim_dfinsupp_le_aux :
    ∀ (m k : ℕ) (H : Fin m → Type v) [∀ i, AddCommGroup (H i)] [∀ i, Module Rᵐᵒᵖ (H i)],
      (∀ i, IsHollowModule R (H i)) →
      ∀ (Q : Fin k → Type v) [∀ j, AddCommGroup (Q j)] [∀ j, Module Rᵐᵒᵖ (Q j)]
      [∀ j, Nontrivial (Q j)]
      (φ : (Π₀ i : Fin m, H i) →ₗ[Rᵐᵒᵖ] (Π₀ j : Fin k, Q j)),
      Function.Surjective φ → k ≤ m
  | 0, k, H, _, _, _, Q, _, _, hQ, φ, hφ => by
    cases k with
    | zero => exact le_rfl
    | succ r =>
      exfalso
      have := hQ 0
      obtain ⟨q, hq⟩ := exists_ne (0 : Q 0)
      obtain ⟨x, hx⟩ := hφ (DFinsupp.single 0 q)
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, map_zero] at hx
      exact hq (by simpa using (congrFun (congrArg DFunLike.coe hx) 0).symm)
  | m + 1, 0, _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | m + 1, r + 1, H, _, _, hH, Q, _, _, hQ, φ, hφ => by
    let ιPrev := dfinsuppInitEmb (R := R) H
    let ιLast := dfinsuppSingle (R := R) H (Fin.last m)
    let V : Submodule Rᵐᵒᵖ (Π₀ j : Fin (r + 1), Q j) := LinearMap.range (φ.comp ιPrev)
    let X := (Π₀ j : Fin (r + 1), Q j) ⧸ V
    let ψ : H (Fin.last m) →ₗ[Rᵐᵒᵖ] X := V.mkQ.comp (φ.comp ιLast)
    have hψ : Function.Surjective ψ := by
      intro ybar
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective V ybar
      obtain ⟨x, rfl⟩ := hφ y
      let xPrev : Π₀ i : Fin m, H i.castSucc := dfinsuppReindex (R := R) Fin.castSucc H x
      have hx_split : ιPrev xPrev + ιLast (x (Fin.last m)) = x := by
        apply (dfinsuppFunEquiv (R := R) H).injective
        ext i
        refine Fin.lastCases ?_ ?_ i
        · have h1 : (dfinsuppFunEquiv (R := R) H) (ιPrev xPrev) (Fin.last m) = 0 := by
            simp [ιPrev, dfinsuppInitEmb]
          have h2 : (dfinsuppFunEquiv (R := R) H) (ιLast (x (Fin.last m))) (Fin.last m) =
              x (Fin.last m) := by
            simp [ιLast, dfinsuppSingle, dfinsuppFunEquiv]
          rw [map_add, Pi.add_apply, h1, h2, zero_add]
          rfl
        · intro a
          have h1 : (dfinsuppFunEquiv (R := R) H) (ιPrev xPrev) a.castSucc = x a.castSucc := by
            have hxprev_a : (dfinsuppFunEquiv (R := R) (fun i : Fin m ↦ H i.castSucc)) xPrev a =
                x a.castSucc := rfl
            simpa [ιPrev, dfinsuppInitEmb] using hxprev_a
          have h2 : (dfinsuppFunEquiv (R := R) H) (ιLast (x (Fin.last m))) a.castSucc = 0 := by
            change DFinsupp.single (Fin.last m) (x (Fin.last m)) a.castSucc = 0
            exact DFinsupp.single_eq_of_ne (Fin.castSucc_ne_last a)
          rw [map_add, Pi.add_apply, h1, h2, add_zero]
          rfl
      refine ⟨x (Fin.last m), ?_⟩
      have hmemV : φ (ιPrev xPrev) ∈ V := LinearMap.mem_range_self _ xPrev
      calc ψ (x (Fin.last m))
          = V.mkQ (φ (ιLast (x (Fin.last m)))) := rfl
        _ = V.mkQ (φ (ιPrev xPrev)) + V.mkQ (φ (ιLast (x (Fin.last m)))) := by
            rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero V).mpr hmemV, zero_add]
        _ = V.mkQ (φ (ιPrev xPrev + ιLast (x (Fin.last m)))) := by
            rw [← map_add, ← map_add]
        _ = V.mkQ (φ x) := by rw [hx_split]
    rcases subsingleton_or_nontrivial X with hsub | hnt
    · have hVtop : V = ⊤ := Submodule.Quotient.subsingleton_iff.mp hsub
      have hsurjPrev : Function.Surjective (φ.comp ιPrev) := LinearMap.range_eq_top.mp hVtop
      exact Nat.le_succ_of_le
        (couniformDim_dfinsupp_le_aux m (r + 1) (fun i ↦ H i.castSucc)
          (fun i ↦ hH i.castSucc) Q (φ.comp ιPrev) hsurjPrev)
    · have hX_hollow : IsHollowModule R X := (hH (Fin.last m)).of_surjective ψ hψ
      let I : Fin (r + 1) → Submodule Rᵐᵒᵖ X :=
        fun j ↦ LinearMap.range (V.mkQ.comp (dfinsuppSingle Q j))
      have hIsup : (⨆ j : Fin (r + 1), I j) = ⊤ := by
        rw [eq_top_iff]
        intro ybar _
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective V ybar
        have hy : y ∈ (⊤ : Submodule Rᵐᵒᵖ (Π₀ j : Fin (r + 1), Q j)) := trivial
        rw [← DFinsupp.iSup_range_lsingle] at hy
        have hmap : V.mkQ y ∈
            Submodule.map V.mkQ (⨆ j : Fin (r + 1), LinearMap.range (dfinsuppSingle Q j)) :=
          Submodule.mem_map_of_mem hy
        rw [Submodule.map_iSup] at hmap
        simp_rw [← LinearMap.range_comp] at hmap
        exact hmap
      obtain ⟨j₀, hj₀⟩ := hX_hollow.exists_eq_top_of_iSup_eq_top (r + 1) I hIsup
      let pRest := dfinsuppReindex (R := R) j₀.succAbove Q
      have hpRest : Function.Surjective pRest :=
        dfinsuppReindex_surjective Fin.succAbove_right_injective Q
      have hsurjRest : Function.Surjective (pRest.comp (φ.comp ιPrev)) := by
        intro z
        obtain ⟨y, rfl⟩ := hpRest z
        have hy_mem : V.mkQ y ∈ I j₀ := by rw [hj₀]; trivial
        obtain ⟨q, hq⟩ := hy_mem
        have hdiff_mem : y - DFinsupp.single j₀ q ∈ V := by
          rw [← Submodule.Quotient.mk_eq_zero V, Submodule.Quotient.mk_sub, sub_eq_zero]
          exact hq.symm
        obtain ⟨u, hu⟩ := hdiff_mem
        refine ⟨u, ?_⟩
        have hsingle : pRest (DFinsupp.single j₀ q) = 0 := by
          apply (dfinsuppFunEquiv (R := R) _).injective
          ext a
          have h1 : (dfinsuppFunEquiv (R := R) _) (pRest (DFinsupp.single j₀ q)) a =
              DFinsupp.single j₀ q (j₀.succAbove a) := rfl
          rw [h1, DFinsupp.single_eq_of_ne (Fin.succAbove_ne j₀ a)]
          rfl
        have hu' : φ (ιPrev u) = y - DFinsupp.single j₀ q := hu
        calc pRest (φ (ιPrev u))
            = pRest (y - DFinsupp.single j₀ q) := by rw [hu']
          _ = pRest y - pRest (DFinsupp.single j₀ q) := map_sub pRest _ _
          _ = pRest y := by rw [hsingle, sub_zero]
      exact Nat.succ_le_succ
        (couniformDim_dfinsupp_le_aux m r (fun i ↦ H i.castSucc)
          (fun i ↦ hH i.castSucc) (fun a ↦ Q (j₀.succAbove a))
          (pRest.comp (φ.comp ιPrev)) hsurjRest)

private theorem couniformDim_dfinsupp_le_of_isHollowModule (m : ℕ) (H : Fin m → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module Rᵐᵒᵖ (H i)] (hH : ∀ i, IsHollowModule R (H i)) :
    couniformDim R (Π₀ i : Fin m, H i) ≤ (m : ℕ∞) := by
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨Q, _, _, hQ, φ, hφ⟩ := hasCouniformSurj_iff_exists_dfinsupp.mp hk
  exact Nat.cast_le.mpr (couniformDim_dfinsupp_le_aux m k H hH Q φ hφ)

/-! ### Proposition 4.2 (b) and Proposition 4.2 (a)(3) -/

/-- Right `R`-linearly equivalent modules have equal couniform dimension. -/
theorem couniformDim_congr {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂]
    (e : M₁ ≃ₗ[Rᵐᵒᵖ] M₂) :
    couniformDim R M₁ = couniformDim R M₂ := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨k, hk, rfl⟩
    exact natCast_le_couniformDim_iff.mpr (hk.of_surjective e.symm.toLinearMap e.symm.surjective)
  · rintro _ ⟨k, hk, rfl⟩
    exact natCast_le_couniformDim_iff.mpr (hk.of_surjective e.toLinearMap e.surjective)

/-- Proposition 4.2 (b) (`\label{Proposition1.5Couniform}`): ${\rm corank}(M_R) < \infty$ if and
only if there exist `k : ℕ`, submodules `K_0, ..., K_{k-1}` such that each `M ⧸ K_i` is hollow,
and a surjective right `R`-linear map `φ : M →ₗ[Rᵐᵒᵖ] Π₀ i : Fin k, M ⧸ K_i` with superfluous
kernel. -/
theorem couniformDim_lt_top_iff :
    couniformDim R M < ⊤ ↔
      ∃ (k : ℕ) (K : Fin k → Submodule Rᵐᵒᵖ M)
        (φ : M →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin k, M ⧸ K i)),
        (∀ i, IsHollowModule R (M ⧸ K i)) ∧ Function.Surjective φ ∧
          TauCeti.IsSuperfluous (LinearMap.ker φ) := by
  constructor
  · intro hfin
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    have hk_eq : couniformDim R M = (k : ℕ∞) := hk.symm
    obtain ⟨⟨K, hK, φ, hφ⟩, hnot⟩ := couniformDim_eq_natCast_iff.mp hk_eq
    refine ⟨k, K, φ, ?_, hφ, ?_⟩
    · intro i
      rw [isHollowModule_iff_sup_ne_top]
      refine ⟨Submodule.Quotient.nontrivial_iff.mpr (hK i), ?_⟩
      revert i
      cases k with
      | zero => intro i; exact Fin.elim0 i
      | succ m =>
        intro i A B hA hB hsup
        let projRest := dfinsuppReindex (R := R) i.succAbove (fun j ↦ M ⧸ K j)
        have hprojRest : Function.Surjective projRest :=
          dfinsuppReindex_surjective Fin.succAbove_right_injective _
        have hRest : HasCouniformSurj R (Π₀ l : Fin m, M ⧸ K (i.succAbove l)) m :=
          hasCouniformSurj_iff_exists_dfinsupp.mpr
            ⟨fun l ↦ M ⧸ K (i.succAbove l), inferInstance, inferInstance,
              fun l ↦ Submodule.Quotient.nontrivial_iff.mpr (hK _), LinearMap.id,
              Function.surjective_id⟩
        have := Submodule.Quotient.nontrivial_iff.mpr hA
        have := Submodule.Quotient.nontrivial_iff.mpr hB
        have hAB : HasCouniformSurj R (M ⧸ K i) 2 :=
          (hasCouniformSurj_prod hasCouniformSurj_one_of_nontrivial
            hasCouniformSurj_one_of_nontrivial).of_surjective
            (prodQuotientMap A B) (prodQuotientMap_surjective hsup)
        have htotal : HasCouniformSurj R
            ((Π₀ l : Fin m, M ⧸ K (i.succAbove l)) × (M ⧸ K i)) (m + 2) :=
          hasCouniformSurj_prod hRest hAB
        let splitMap : (Π₀ j : Fin (m + 1), M ⧸ K j) →ₗ[Rᵐᵒᵖ]
            ((Π₀ l : Fin m, M ⧸ K (i.succAbove l)) × (M ⧸ K i)) :=
          LinearMap.prod projRest (DFinsupp.lapply i)
        have hsplit : Function.Surjective splitMap := by
          rintro ⟨y, q⟩
          obtain ⟨x, hx⟩ := hprojRest y
          refine ⟨x + DFinsupp.single i (q - x i), Prod.ext ?_ ?_⟩
          · apply (dfinsuppFunEquiv (R := R) _).injective
            ext l
            have hne : i ≠ i.succAbove l := (Fin.succAbove_ne i l).symm
            have hxl : projRest x l = y l := by rw [hx]
            simpa [splitMap, projRest, dfinsuppReindex, dfinsuppFunEquiv,
              DFinsupp.single_eq_of_ne hne] using hxl
          · simp [splitMap]
        exact hnot ((htotal.of_surjective splitMap hsplit).of_surjective φ hφ)
    · refine TauCeti.isSuperfluous_iff.mpr fun L hsup ↦ ?_
      by_contra hL
      have := Submodule.Quotient.nontrivial_iff.mpr hL
      have hsurj : HasCouniformSurj R (Π₀ j : Fin k, M ⧸ K j) k :=
        hasCouniformSurj_iff_exists_dfinsupp.mpr
          ⟨fun j ↦ M ⧸ K j, inferInstance, inferInstance,
            fun j ↦ Submodule.Quotient.nontrivial_iff.mpr (hK j), LinearMap.id,
            Function.surjective_id⟩
      have hprod : HasCouniformSurj R ((Π₀ j : Fin k, M ⧸ K j) × (M ⧸ L)) (k + 1) :=
        hasCouniformSurj_prod hsurj hasCouniformSurj_one_of_nontrivial
      have hsurj_prod : Function.Surjective (LinearMap.prod φ L.mkQ) := by
        rintro ⟨y, z⟩
        obtain ⟨a, ha⟩ := hφ y
        obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective L z
        have hab : a - b ∈ LinearMap.ker φ ⊔ L := by rw [hsup]; trivial
        rw [Submodule.mem_sup] at hab
        obtain ⟨u, hu, v, hv, hdiff⟩ := hab
        refine ⟨a - u, Prod.ext ?_ ?_⟩
        · rw [LinearMap.mem_ker] at hu
          simp [map_sub, hu, ha]
        · have hstep : a - u = b + v := by
            have h1 : a - b - u = v := sub_eq_of_eq_add' hdiff.symm
            calc a - u = a - b - u + b := by abel
              _ = v + b := by rw [h1]
              _ = b + v := add_comm _ _
          simp [hstep, (Submodule.Quotient.mk_eq_zero L).mpr hv]
      exact hnot (hprod.of_surjective (LinearMap.prod φ L.mkQ) hsurj_prod)
  · rintro ⟨k, K, φ, hK_hollow, hφ, hker⟩
    rw [couniformDim_quotient_eq_of_isSuperfluous hker,
      couniformDim_congr (φ.quotKerEquivOfSurjective hφ)]
    exact lt_of_le_of_lt (couniformDim_dfinsupp_le_of_isHollowModule k _ hK_hollow)
      (WithTop.coe_lt_top k)

/-- Proposition 4.2 (b) (`\label{Proposition1.5Couniform}`), general hollow summand form:
${\rm corank}(M_R) < \infty$ if and only if there exist `k : ℕ`, hollow right `R`-modules
`H_0, ..., H_{k-1}`, and a surjective right `R`-linear map `φ : M →ₗ[Rᵐᵒᵖ] Π₀ i : Fin k, H i`
with superfluous kernel. -/
theorem couniformDim_lt_top_iff_exists_hollow :
    couniformDim R M < ⊤ ↔
      ∃ (k : ℕ) (H : Fin k → Type v) (_ : ∀ i, AddCommGroup (H i))
        (_ : ∀ i, Module Rᵐᵒᵖ (H i)) (φ : M →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin k, H i)),
        (∀ i, IsHollowModule R (H i)) ∧ Function.Surjective φ ∧
          TauCeti.IsSuperfluous (LinearMap.ker φ) := by
  rw [couniformDim_lt_top_iff]
  refine ⟨fun ⟨k, K, φ, hK, hφ, hker⟩ ↦
      ⟨k, fun i ↦ M ⧸ K i, inferInstance, inferInstance, φ, hK, hφ, hker⟩,
    fun ⟨k, H, _, _, φ, hH, hφ, hker⟩ ↦ ?_⟩
  rw [couniformDim_lt_top_iff.symm, couniformDim_quotient_eq_of_isSuperfluous hker,
    couniformDim_congr (φ.quotKerEquivOfSurjective hφ)]
  exact lt_of_le_of_lt (couniformDim_dfinsupp_le_of_isHollowModule k H hH) (WithTop.coe_lt_top k)

private def dfinsuppSnocEquiv {m : ℕ} (M : Fin (m + 1) → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)] :
    (Π₀ i : Fin (m + 1), M i) ≃ₗ[Rᵐᵒᵖ]
      (Π₀ i : Fin m, M i.castSucc) × M (Fin.last m) :=
  (dfinsuppFunEquiv (R := R) M).trans
    (({ toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨f₁, f₂⟩ ↦ by ext i <;> simp
        map_add' := fun _ _ ↦ by ext <;> rfl
        map_smul' := fun _ _ ↦ by ext <;> rfl } :
      (∀ i : Fin (m + 1), M i) ≃ₗ[Rᵐᵒᵖ]
        ((∀ i : Fin m, M i.castSucc) × M (Fin.last m))).trans
      (LinearEquiv.prodCongr (dfinsuppFunEquiv (R := R) _).symm
        (LinearEquiv.refl Rᵐᵒᵖ (M (Fin.last m)))))

private theorem couniformDim_prod_hollow_le {X : Type v} {Y : Type v}
    [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    (hY : IsHollowModule R Y) :
    couniformDim R (X × Y) ≤ couniformDim R X + 1 := by
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  cases k with
  | zero => simp
  | succ r =>
    obtain ⟨Q, _, _, hQ, φ, hφ⟩ := hasCouniformSurj_iff_exists_dfinsupp.mp hk
    let V : Submodule Rᵐᵒᵖ (Π₀ j : Fin (r + 1), Q j) :=
      LinearMap.range (φ.comp (LinearMap.inl Rᵐᵒᵖ X Y))
    let Z := (Π₀ j : Fin (r + 1), Q j) ⧸ V
    let ψ : Y →ₗ[Rᵐᵒᵖ] Z := V.mkQ.comp (φ.comp (LinearMap.inr Rᵐᵒᵖ X Y))
    have hψ : Function.Surjective ψ := by
      intro zbar
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective V zbar
      obtain ⟨⟨x, y⟩, rfl⟩ := hφ q
      refine ⟨y, ?_⟩
      have hsplit : (x, y) = LinearMap.inl Rᵐᵒᵖ X Y x + LinearMap.inr Rᵐᵒᵖ X Y y := by
        ext <;> simp
      have hmemV : φ (LinearMap.inl Rᵐᵒᵖ X Y x) ∈ V := LinearMap.mem_range_self _ x
      calc ψ y = V.mkQ (φ (LinearMap.inr Rᵐᵒᵖ X Y y)) := rfl
        _ = V.mkQ (φ (LinearMap.inl Rᵐᵒᵖ X Y x)) + V.mkQ (φ (LinearMap.inr Rᵐᵒᵖ X Y y)) := by
            rw [Submodule.mkQ_apply, Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero V).mpr hmemV, zero_add]
        _ = V.mkQ (φ (LinearMap.inl Rᵐᵒᵖ X Y x + LinearMap.inr Rᵐᵒᵖ X Y y)) := by
            rw [← map_add, ← map_add]
        _ = V.mkQ (φ (x, y)) := by rw [← hsplit]
    rcases subsingleton_or_nontrivial Z with hsub | hnt
    · have hVtop : V = ⊤ := Submodule.Quotient.subsingleton_iff.mp hsub
      have hsurjX : Function.Surjective (φ.comp (LinearMap.inl Rᵐᵒᵖ X Y)) :=
        LinearMap.range_eq_top.mp hVtop
      have hX : HasCouniformSurj R X (r + 1) :=
        hasCouniformSurj_iff_exists_dfinsupp.mpr ⟨Q, inferInstance, inferInstance, hQ, _, hsurjX⟩
      exact le_trans (natCast_le_couniformDim_iff.mpr hX) le_self_add
    · have hZ_hollow : IsHollowModule R Z := hY.of_surjective ψ hψ
      let I : Fin (r + 1) → Submodule Rᵐᵒᵖ Z :=
        fun j ↦ LinearMap.range (V.mkQ.comp (dfinsuppSingle Q j))
      have hIsup : (⨆ j : Fin (r + 1), I j) = ⊤ := by
        rw [eq_top_iff]
        intro zbar _
        obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective V zbar
        have hq : q ∈ (⊤ : Submodule Rᵐᵒᵖ (Π₀ j : Fin (r + 1), Q j)) := trivial
        rw [← DFinsupp.iSup_range_lsingle] at hq
        have hmap : V.mkQ q ∈
            Submodule.map V.mkQ (⨆ j : Fin (r + 1), LinearMap.range (dfinsuppSingle Q j)) :=
          Submodule.mem_map_of_mem hq
        rw [Submodule.map_iSup] at hmap
        simp_rw [← LinearMap.range_comp] at hmap
        exact hmap
      obtain ⟨j₀, hj₀⟩ := hZ_hollow.exists_eq_top_of_iSup_eq_top (r + 1) I hIsup
      let pRest := dfinsuppReindex (R := R) j₀.succAbove Q
      have hpRest : Function.Surjective pRest :=
        dfinsuppReindex_surjective Fin.succAbove_right_injective Q
      have hsurjRest :
          Function.Surjective (pRest.comp (φ.comp (LinearMap.inl Rᵐᵒᵖ X Y))) := by
        intro z
        obtain ⟨y, rfl⟩ := hpRest z
        have hy_mem : V.mkQ y ∈ I j₀ := by rw [hj₀]; trivial
        obtain ⟨q₀, hq₀⟩ := hy_mem
        have hdiff_mem : y - DFinsupp.single j₀ q₀ ∈ V := by
          rw [← Submodule.Quotient.mk_eq_zero V, Submodule.Quotient.mk_sub, sub_eq_zero]
          exact hq₀.symm
        obtain ⟨x, hx⟩ := hdiff_mem
        refine ⟨x, ?_⟩
        have hsingle : pRest (DFinsupp.single j₀ q₀) = 0 := by
          apply (dfinsuppFunEquiv (R := R) _).injective
          ext a
          have h1 : (dfinsuppFunEquiv (R := R) _) (pRest (DFinsupp.single j₀ q₀)) a =
              DFinsupp.single j₀ q₀ (j₀.succAbove a) := rfl
          rw [h1, DFinsupp.single_eq_of_ne (Fin.succAbove_ne j₀ a)]
          rfl
        have hx' : φ (LinearMap.inl Rᵐᵒᵖ X Y x) = y - DFinsupp.single j₀ q₀ := hx
        calc pRest (φ (LinearMap.inl Rᵐᵒᵖ X Y x))
            = pRest (y - DFinsupp.single j₀ q₀) := by rw [hx']
          _ = pRest y - pRest (DFinsupp.single j₀ q₀) := map_sub pRest _ _
          _ = pRest y := by rw [hsingle, sub_zero]
      have hXr : HasCouniformSurj R X r :=
        hasCouniformSurj_iff_exists_dfinsupp.mpr
          ⟨fun a ↦ Q (j₀.succAbove a), inferInstance, inferInstance, fun a ↦ hQ _, _, hsurjRest⟩
      have hle : (r : ℕ∞) ≤ couniformDim R X := natCast_le_couniformDim_iff.mpr hXr
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left hle 1

private theorem couniformDim_prod_dfinsupp_hollow_le {X : Type v}
    [AddCommGroup X] [Module Rᵐᵒᵖ X] :
    ∀ (b : ℕ) (hb : Fin b → Type v) [∀ j, AddCommGroup (hb j)] [∀ j, Module Rᵐᵒᵖ (hb j)],
      (∀ j, IsHollowModule R (hb j)) →
      couniformDim R (X × (Π₀ j : Fin b, hb j)) ≤ couniformDim R X + (b : ℕ∞)
  | 0, hb, _, _, _ => by
    have hsub : Subsingleton (Π₀ j : Fin 0, hb j) := ⟨fun a b ↦ by ext j; exact Fin.elim0 j⟩
    have e : (X × (Π₀ j : Fin 0, hb j)) ≃ₗ[Rᵐᵒᵖ] X :=
      { toFun := Prod.fst
        invFun := fun x ↦ (x, 0)
        left_inv := fun ⟨x, z⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 z)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [couniformDim_congr e]
    simp
  | n + 1, hb, _, _, hH => by
    let e : (X × (Π₀ j : Fin (n + 1), hb j)) ≃ₗ[Rᵐᵒᵖ]
        (X × (Π₀ j : Fin n, hb j.castSucc)) × hb (Fin.last n) :=
      ((LinearEquiv.refl Rᵐᵒᵖ X).prodCongr (dfinsuppSnocEquiv (R := R) hb)).trans
        (LinearEquiv.prodAssoc Rᵐᵒᵖ X (Π₀ j : Fin n, hb j.castSucc) (hb (Fin.last n))).symm
    rw [couniformDim_congr e, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact (couniformDim_prod_hollow_le (hH (Fin.last n))).trans
      (add_le_add_left (couniformDim_prod_dfinsupp_hollow_le n _ (fun j ↦ hH j.castSucc)) 1)

/-- Additivity of couniform dimension over binary products of right `R`-modules. -/
theorem couniformDim_prod {M₁ : Type v} {M₂ : Type v}
    [AddCommGroup M₁] [Module Rᵐᵒᵖ M₁] [AddCommGroup M₂] [Module Rᵐᵒᵖ M₂] :
    couniformDim R (M₁ × M₂) = couniformDim R M₁ + couniformDim R M₂ := by
  refine le_antisymm ?_ ?_
  · by_cases h1 : couniformDim R M₁ = ⊤
    · simp [h1]
    by_cases h2 : couniformDim R M₂ = ⊤
    · simp [h2]
    obtain ⟨a, ha, _, _, φ₁, hH₁, hφ₁, hker₁⟩ :=
      couniformDim_lt_top_iff_exists_hollow.mp (lt_top_iff_ne_top.mpr h1)
    obtain ⟨b, hb, _, _, φ₂, hH₂, hφ₂, hker₂⟩ :=
      couniformDim_lt_top_iff_exists_hollow.mp (lt_top_iff_ne_top.mpr h2)
    have ha_le : couniformDim R (Π₀ i : Fin a, ha i) ≤ (a : ℕ∞) :=
      couniformDim_dfinsupp_le_of_isHollowModule a ha hH₁
    have ha_eq : couniformDim R M₁ = (a : ℕ∞) := by
      rw [couniformDim_quotient_eq_of_isSuperfluous hker₁,
        couniformDim_congr (φ₁.quotKerEquivOfSurjective hφ₁)]
      refine le_antisymm ha_le ?_
      exact natCast_le_couniformDim_iff.mpr
        (hasCouniformSurj_iff_exists_dfinsupp.mpr
          ⟨ha, inferInstance, inferInstance, fun i ↦ (hH₁ i).1, LinearMap.id,
            Function.surjective_id⟩)
    have hb_eq : couniformDim R M₂ = (b : ℕ∞) := by
      rw [couniformDim_quotient_eq_of_isSuperfluous hker₂,
        couniformDim_congr (φ₂.quotKerEquivOfSurjective hφ₂)]
      refine le_antisymm (couniformDim_dfinsupp_le_of_isHollowModule b hb hH₂) ?_
      exact natCast_le_couniformDim_iff.mpr
        (hasCouniformSurj_iff_exists_dfinsupp.mpr
          ⟨hb, inferInstance, inferInstance, fun j ↦ (hH₂ j).1, LinearMap.id,
            Function.surjective_id⟩)
    rw [ha_eq, hb_eq]
    let Φ : (M₁ × M₂) →ₗ[Rᵐᵒᵖ] (Π₀ i : Fin a, ha i) × (Π₀ j : Fin b, hb j) :=
      LinearMap.prodMap φ₁ φ₂
    have hΦ : Function.Surjective Φ := hφ₁.prodMap hφ₂
    have hkerΦ : TauCeti.IsSuperfluous (LinearMap.ker Φ) := by
      have hker_eq : LinearMap.ker Φ =
          Submodule.map (LinearMap.inl Rᵐᵒᵖ M₁ M₂) (LinearMap.ker φ₁) ⊔
            Submodule.map (LinearMap.inr Rᵐᵒᵖ M₁ M₂) (LinearMap.ker φ₂) := by
        ext ⟨x, y⟩
        simp only [Φ, LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero,
          Submodule.mem_sup, Submodule.mem_map, LinearMap.inl_apply, LinearMap.inr_apply]
        constructor
        · rintro ⟨hx, hy⟩
          exact ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, hxy⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          exact ⟨by simpa using hx', by simpa using hy'⟩
      rw [hker_eq]
      exact (hker₁.map (LinearMap.inl Rᵐᵒᵖ M₁ M₂)).sup (hker₂.map (LinearMap.inr Rᵐᵒᵖ M₁ M₂))
    rw [couniformDim_quotient_eq_of_isSuperfluous hkerΦ,
      couniformDim_congr (Φ.quotKerEquivOfSurjective hΦ)]
    exact (couniformDim_prod_dfinsupp_hollow_le b hb hH₂).trans
      (add_le_add_left ha_le (b : ℕ∞))
  · cases h1 : couniformDim R M₁ with
    | top =>
      have htop : couniformDim R (M₁ × M₂) = ⊤ :=
        couniformDim_eq_top_iff.mpr fun k ↦ by
          simpa using hasCouniformSurj_prod (couniformDim_eq_top_iff.mp h1 k)
            (HasCouniformSurj.zero (R := R) (M := M₂))
      simp [htop]
    | coe a =>
      cases h2 : couniformDim R M₂ with
      | top =>
        have htop : couniformDim R (M₁ × M₂) = ⊤ :=
          couniformDim_eq_top_iff.mpr fun k ↦ by
            simpa using hasCouniformSurj_prod (HasCouniformSurj.zero (R := R) (M := M₁))
              (couniformDim_eq_top_iff.mp h2 k)
        simp [htop]
      | coe b =>
        rw [← Nat.cast_add]
        exact natCast_le_couniformDim_iff.mpr
          (hasCouniformSurj_prod (natCast_le_couniformDim_iff.mp (h1 ▸ le_rfl))
            (natCast_le_couniformDim_iff.mp (h2 ▸ le_rfl)))

/-- Proposition 4.2 (a)(3) (`\label{proposition1.3couniform}`): for any finite family of right
`R`-modules `M_0, ..., M_{n-1}`,
${\rm corank}\left(\bigoplus_{i=0}^{n-1} M_i\right) = \sum_{i=0}^{n-1} {\rm corank}(M_i)$. -/
theorem couniformDim_dfinsupp {n : ℕ} (M : Fin n → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)] :
    couniformDim R (Π₀ i : Fin n, M i) = ∑ i : Fin n, couniformDim R (M i) := by
  induction n with
  | zero =>
    have hsub : Subsingleton (Π₀ i : Fin 0, M i) := ⟨fun a b ↦ by ext i; exact Fin.elim0 i⟩
    simp [couniformDim_subsingleton hsub]
  | succ m ih =>
    rw [couniformDim_congr (dfinsuppSnocEquiv (R := R) M), couniformDim_prod,
      ih (fun i ↦ M i.castSucc), Fin.sum_univ_castSucc]

end CouniformDim

/-! ### Bass modules and right perfect rings -/

section BassAndPerfect

/-- A right `R`-module `M` is a **right Bass module** if every proper submodule of `M` is
contained in a maximal submodule of `M` (Faith 1995, p. 205), i.e. the submodule lattice
`Submodule Rᵐᵒᵖ M` is coatomic. -/
def IsBassModule (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  IsCoatomic (Submodule Rᵐᵒᵖ M)

/-- A ring `R` is **right perfect** if `R ⧸ Ring.jacobson R` is semisimple and its Jacobson
radical `Ring.jacobson R` is left `T`-nilpotent: for every sequence `(a_n)` in `Ring.jacobson R`,
there exists `k : ℕ` with `a_k * a_{k-1} * ... * a_0 = 0` (Lam 1991, Theorem 23.20 / §24). -/
def IsRightPerfectRing (R : Type u) [Ring R] : Prop :=
  IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧
    ∀ a : ℕ → Ring.jacobson R,
      ∃ k : ℕ, ((List.range (k + 1)).map (fun i ↦ (a (k - i) : R))).prod = 0

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Left semisimplicity of a ring implies right semisimplicity (`IsSemisimpleRing Sᵐᵒᵖ`). -/
theorem isSemisimpleRing_opposite {S : Type u} [Ring S] [IsSemisimpleRing S] :
    IsSemisimpleRing Sᵐᵒᵖ := by
  rw [IsSemisimpleRing, isSemisimpleModule_iff]
  refine ⟨fun I ↦ ?_⟩
  let E : Set (Ideal S) :=
    { J : Ideal S | ∃ e : S, op e ∈ I ∧ e * e = e ∧ J = Ideal.span {e} }
  have hE : E.Nonempty :=
    ⟨⊥, 0, I.zero_mem, mul_zero 0, (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
  obtain ⟨J₀, hJ₀_mem, hJ₀_max⟩ := WellFounded.has_min wellFounded_gt E hE
  obtain ⟨e₀, he₀_mem, he₀_idem, rfl⟩ := hJ₀_mem
  have habsorb : ∀ x ∈ I, unop x = e₀ * unop x := by
    intro x hx
    set s := unop x
    set y := s - e₀ * s
    have hy_mem : op y ∈ I := by
      have hop : op y = x - op s • op e₀ := by
        apply unop_injective
        simp [y, s]
      rw [hop]
      exact I.sub_mem hx (I.smul_mem (op s) he₀_mem)
    have he₀y : e₀ * y = 0 := by
      calc e₀ * y = e₀ * s - (e₀ * e₀) * s := by simp [y, mul_sub, mul_assoc]
        _ = 0 := by rw [he₀_idem, sub_self]
    obtain ⟨f, hf_idem, hf_span⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {y})
    have hy_span_f : y ∈ Ideal.span {f} := hf_span ▸ Ideal.subset_span (Set.mem_singleton y)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy_span_f
    have hyf : y * f = y := by
      calc y * f = (c * f) * f := by rw [← hc]; rfl
        _ = c * (f * f) := mul_assoc c f f
        _ = y := by rw [hf_idem.eq]; exact hc
    have hf_span_y : f ∈ Ideal.span {y} := hf_span.symm ▸ Ideal.subset_span (Set.mem_singleton f)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hf_span_y
    have hry : r * y = f := hr
    set g := y * r
    have hg_mem : op g ∈ I := by
      have hop : op g = op r • op y := rfl
      rw [hop]
      exact I.smul_mem (op r) hy_mem
    have hg_idem : g * g = g := by
      calc g * g = y * (r * y) * r := by simp [g, mul_assoc]
        _ = (y * f) * r := by rw [hry]
        _ = g := by rw [hyf]
    have hgy : g * y = y := by
      calc g * y = y * (r * y) := by simp [g, mul_assoc]
        _ = y := by rw [hry, hyf]
    have he₀g : e₀ * g = 0 := by
      calc e₀ * g = (e₀ * y) * r := by simp [g, mul_assoc]
        _ = 0 := by rw [he₀y, zero_mul]
    set e₁ := e₀ + g - g * e₀
    have he₁_mem : op e₁ ∈ I := by
      have hop : op e₁ = op e₀ + op g - op e₀ • op g := by
        apply unop_injective
        simp [e₁, sub_eq_add_neg]
      rw [hop]
      exact I.sub_mem (I.add_mem he₀_mem hg_mem) (I.smul_mem (op e₀) hg_mem)
    have he₁_e₀ : e₁ * e₀ = e₀ := by
      calc e₁ * e₀ = e₀ * e₀ + g * e₀ - g * (e₀ * e₀) := by simp [e₁, add_mul, sub_mul, mul_assoc]
        _ = e₀ := by rw [he₀_idem, add_sub_cancel_right]
    have he₁_g : e₁ * g = g := by
      calc e₁ * g = e₀ * g + g * g - g * (e₀ * g) := by simp [e₁, add_mul, sub_mul, mul_assoc]
        _ = g := by rw [he₀g, hg_idem, mul_zero, zero_add, sub_zero]
    have he₁_idem : e₁ * e₁ = e₁ := by
      calc e₁ * e₁ = e₁ * e₀ + e₁ * g - (e₁ * g) * e₀ := by
            simp [e₁, mul_add, mul_sub, mul_assoc]
        _ = e₁ := by rw [he₁_e₀, he₁_g]
    have hle : Ideal.span {e₀} ≤ Ideal.span {e₁} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_span_singleton.mpr
          ⟨e₀, by
            change e₀ * e₁ = e₀
            calc e₀ * e₁ = e₀ * e₀ + e₀ * g - (e₀ * g) * e₀ := by
                  simp [e₁, mul_add, mul_sub, mul_assoc]
              _ = e₀ := by rw [he₀_idem, he₀g, zero_mul, add_zero, sub_zero]⟩))
    have heq_span : Ideal.span {e₁} = Ideal.span {e₀} := by
      by_contra hne
      exact hJ₀_max (Ideal.span {e₁}) ⟨e₁, he₁_mem, he₁_idem, rfl⟩
        (lt_of_le_of_ne hle (Ne.symm hne))
    have he₁_in : e₁ ∈ Ideal.span {e₀} := heq_span ▸ Ideal.subset_span (Set.mem_singleton e₁)
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp he₁_in
    have hu' : u * e₀ = e₁ := hu
    have he₁_eq_e₀ : e₁ = e₀ := by
      calc e₁ = u * e₀ := hu'.symm
        _ = u * (e₀ * e₀) := by rw [he₀_idem]
        _ = (u * e₀) * e₀ := (mul_assoc u e₀ e₀).symm
        _ = e₁ * e₀ := by rw [hu']
        _ = e₀ := he₁_e₀
    have hg_zero : g = 0 := by
      calc g = e₁ * g := he₁_g.symm
        _ = e₀ * g := by rw [he₁_eq_e₀]
        _ = 0 := he₀g
    have hy_zero : y = 0 := by
      calc y = g * y := hgy.symm
        _ = 0 := by rw [hg_zero, zero_mul]
    exact sub_eq_zero.mp hy_zero
  refine ⟨Ideal.span {op (1 - e₀)}, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro z ⟨hzI, hzJ⟩
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp hzJ
    have h1 : unop z = e₀ * unop z := habsorb z hzI
    have hw' : w * op (1 - e₀) = z := hw
    have h2 : unop z = (1 - e₀) * unop w := by
      simpa using congrArg unop hw'.symm
    rw [Submodule.mem_bot]
    apply unop_injective
    calc unop z = e₀ * unop z := h1
      _ = (e₀ - e₀ * e₀) * unop w := by rw [h2, ← mul_assoc, mul_sub, mul_one]
      _ = 0 := by rw [he₀_idem, sub_self, zero_mul]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    have hdecomp : z = op (unop z) • op e₀ + op (unop z) • op (1 - e₀) := by
      apply unop_injective
      simp [sub_mul]
    rw [hdecomp]
    exact Submodule.add_mem_sup
      (I.smul_mem (op (unop z)) he₀_mem)
      (Submodule.smul_mem _ _ (Ideal.subset_span (Set.mem_singleton _)))

variable (R M)

private def jacobsonRightSubmodule : Submodule Rᵐᵒᵖ M :=
  Submodule.span Rᵐᵒᵖ { m : M | ∃ (r : R) (m₀ : M), r ∈ Ring.jacobson R ∧ m = op r • m₀ }

private structure TNilChain (k : ℕ) where
  a : Fin (k + 1) → Ring.jacobson R
  m : M
  ne_zero :
    op (((List.range (k + 1)).map (fun i ↦ (a ⟨k - i, by omega⟩ : R))).prod) • m ≠ 0

variable {R M}

private noncomputable def tNilChainSucc {k : ℕ} (c : TNilChain R M k)
    (hstep : ∀ (m : M) (s : R), op s • m ≠ 0 →
      ∃ (r : Ring.jacobson R) (m' : M), op ((r : R) * s) • m' ≠ 0) :
    TNilChain R M (k + 1) :=
  let P := ((List.range (k + 1)).map (fun i ↦ (c.a ⟨k - i, by omega⟩ : R))).prod
  let h := hstep c.m P c.ne_zero
  { a := Fin.snoc (α := fun _ ↦ Ring.jacobson R) c.a (Classical.choose h)
    m := Classical.choose (Classical.choose_spec h)
    ne_zero := by
      have hprod :
          ((List.range (k + 2)).map
            (fun i ↦ ((Fin.snoc (α := fun _ ↦ Ring.jacobson R) c.a (Classical.choose h))
              ⟨k + 1 - i, by omega⟩ : R))).prod =
          ((Classical.choose h : Ring.jacobson R) : R) * P := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
        congr 1
        · have hlast : (⟨k + 1 - 0, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
            ext; simp
          rw [hlast, Fin.snoc_last]
        · congr 1
          refine List.map_congr_left fun i hi ↦ ?_
          rw [List.mem_range] at hi
          simp only [Function.comp_apply]
          have hcast : (⟨k + 1 - (i + 1), by omega⟩ : Fin (k + 2)) =
              (⟨k - i, by omega⟩ : Fin (k + 1)).castSucc := by
            ext; simp
          rw [hcast, Fin.snoc_castSucc]
      rw [hprod]
      exact Classical.choose_spec (Classical.choose_spec h) }

private theorem jacobsonRightSubmodule_ne_top_of_leftTNilpotent
    (htnil : ∀ a : ℕ → Ring.jacobson R,
      ∃ k : ℕ, ((List.range (k + 1)).map (fun i ↦ (a (k - i) : R))).prod = 0)
    [Nontrivial M] :
    jacobsonRightSubmodule R M ≠ ⊤ := by
  intro htop
  have hstep : ∀ (m : M) (s : R), op s • m ≠ 0 →
      ∃ (r : Ring.jacobson R) (m' : M), op ((r : R) * s) • m' ≠ 0 := by
    intro m s hsm
    have hm : m ∈ jacobsonRightSubmodule R M := by rw [htop]; trivial
    revert s
    induction hm using Submodule.span_induction with
    | mem x hx =>
      intro s hsm
      obtain ⟨r, m₀, hr, rfl⟩ := hx
      refine ⟨⟨r, hr⟩, m₀, ?_⟩
      simpa [op_mul, mul_smul] using hsm
    | zero =>
      intro s hsm
      exfalso
      exact hsm (smul_zero _)
    | add x y _ _ ihx ihy =>
      intro s hsm
      by_cases hx0 : op s • x = 0
      · apply ihy s
        intro hy0
        apply hsm
        rw [smul_add, hx0, hy0, add_zero]
      · exact ihx s hx0
    | smul u x _ ihx =>
      intro s hsm
      have hus : op ((unop u) * s) • x ≠ 0 := by
        simpa [op_mul, mul_smul] using hsm
      obtain ⟨r, m', hm'⟩ := ihx ((unop u) * s) hus
      refine ⟨⟨(r : R) * unop u, (Ring.jacobson R).mul_mem_right (unop u) r.2⟩, m', ?_⟩
      simpa [mul_assoc] using hm'
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hm₀1 : op (1 : R) • m₀ ≠ 0 := by simpa using hm₀
  let c₀ : TNilChain R M 0 :=
    { a := fun _ ↦ Classical.choose (hstep m₀ 1 hm₀1)
      m := Classical.choose (Classical.choose_spec (hstep m₀ 1 hm₀1))
      ne_zero := by
        simpa using Classical.choose_spec (Classical.choose_spec (hstep m₀ 1 hm₀1)) }
  let chain : ∀ k : ℕ, TNilChain R M k := Nat.rec c₀ (fun _ prev ↦ tNilChainSucc prev hstep)
  have hagree : ∀ (k i : ℕ) (hi : i ≤ k),
      (chain k).a ⟨i, Nat.lt_succ_of_le hi⟩ = (chain i).a (Fin.last i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rfl
    | succ k ih =>
      intro i hi
      rcases Nat.of_le_succ hi with hik | rfl
      · have hcast : (⟨i, Nat.lt_succ_of_le (Nat.le_succ_of_le hik)⟩ : Fin (k + 2)) =
            (⟨i, Nat.lt_succ_of_le hik⟩ : Fin (k + 1)).castSucc := by
          ext; rfl
        change (Fin.snoc (α := fun _ ↦ Ring.jacobson R) (chain k).a _)
          ⟨i, Nat.lt_succ_of_le (Nat.le_succ_of_le hik)⟩ = _
        rw [hcast, Fin.snoc_castSucc]
        exact ih i hik
      · rfl
  let a : ℕ → Ring.jacobson R := fun k ↦ (chain k).a (Fin.last k)
  obtain ⟨k, hk⟩ := htnil a
  have hprod_eq :
      ((List.range (k + 1)).map (fun i ↦ ((chain k).a ⟨k - i, by omega⟩ : R))).prod =
      ((List.range (k + 1)).map (fun i ↦ (a (k - i) : R))).prod := by
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    rw [hagree k (k - i) (by omega)]
  have hne : ((List.range (k + 1)).map (fun i ↦ (a (k - i) : R))).prod ≠ 0 := by
    intro hzero
    apply (chain k).ne_zero
    rw [hprod_eq, hzero, op_zero, zero_smul]
  exact hne hk

variable (R)

private noncomputable def quotJacobsonActAdd (Q : Type v)
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    (sop : (R ⧸ Ring.jacobson R)ᵐᵒᵖ) :
    (Q ⧸ jacobsonRightSubmodule R Q) →+ (Q ⧸ jacobsonRightSubmodule R Q) :=
  Quotient.liftOn' (unop sop)
    (fun r ↦
      { toFun := fun q' ↦ op r • q'
        map_zero' := smul_zero _
        map_add' := fun x y ↦ smul_add _ x y })
    (fun r₁ r₂ hrel ↦ by
      rw [Submodule.quotientRel_def] at hrel
      ext q'
      obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective (jacobsonRightSubmodule R Q) q'
      change (jacobsonRightSubmodule R Q).mkQ (op r₁ • q) =
        (jacobsonRightSubmodule R Q).mkQ (op r₂ • q)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hdiff : op (r₁ - r₂) • q ∈ jacobsonRightSubmodule R Q :=
        Submodule.subset_span ⟨r₁ - r₂, q, hrel, rfl⟩
      have heq : op r₁ • q - op r₂ • q = op (r₁ - r₂) • q := by
        rw [op_sub, sub_smul]
      rwa [heq])

private theorem quotJacobsonActAdd_op_mk (Q : Type v)
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q] (r : R)
    (q' : Q ⧸ jacobsonRightSubmodule R Q) :
    quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) r)) q' = op r • q' :=
  rfl

@[instance_reducible] private noncomputable def quotJacobsonModSop (Q : Type v)
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q] :
    Module (R ⧸ Ring.jacobson R)ᵐᵒᵖ (Q ⧸ jacobsonRightSubmodule R Q) where
  smul sop q' := quotJacobsonActAdd R Q sop q'
  one_smul q' := by
    change quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) 1)) q' = q'
    rw [quotJacobsonActAdd_op_mk, op_one, one_smul]
  mul_smul x y q' := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
    change quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) (ry * rx))) q' =
      quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) rx))
        (quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) ry)) q')
    rw [quotJacobsonActAdd_op_mk, quotJacobsonActAdd_op_mk, quotJacobsonActAdd_op_mk,
      op_mul, mul_smul]
  smul_zero sop := (quotJacobsonActAdd R Q sop).map_zero
  smul_add sop q₁ q₂ := (quotJacobsonActAdd R Q sop).map_add q₁ q₂
  add_smul x y q' := by
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
    change quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) (rx + ry))) q' =
      quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) rx)) q' +
        quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) ry)) q'
    rw [quotJacobsonActAdd_op_mk, quotJacobsonActAdd_op_mk, quotJacobsonActAdd_op_mk,
      op_add, add_smul]
  zero_smul q' := by
    change quotJacobsonActAdd R Q (op (Ideal.Quotient.mk (Ring.jacobson R) 0)) q' = 0
    rw [quotJacobsonActAdd_op_mk, op_zero, zero_smul]

variable {R}

/-- Every right `R`-module over a right perfect ring `R` is a right Bass module
(`\cite[Exercise 24.7]{Lam1991}`). -/
theorem IsRightPerfectRing.isBassModule (hR : IsRightPerfectRing R) :
    IsBassModule R M := by
  refine ⟨fun N ↦ ?_⟩
  by_cases hN : N = ⊤
  · exact Or.inl hN
  right
  let Q := M ⧸ N
  have hQ_nt : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hN
  let JQ := jacobsonRightSubmodule R Q
  have hJQ_ne : JQ ≠ ⊤ := jacobsonRightSubmodule_ne_top_of_leftTNilpotent hR.2
  let Q' := Q ⧸ JQ
  have hQ'_nt : Nontrivial Q' := Submodule.Quotient.nontrivial_iff.mpr hJQ_ne
  let S := R ⧸ Ring.jacobson R
  have hSop_ss : IsSemisimpleRing Sᵐᵒᵖ := @isSemisimpleRing_opposite S _ hR.1
  let modSop : Module Sᵐᵒᵖ Q' := quotJacobsonModSop R Q
  have hQ'_ss : @IsSemisimpleModule Sᵐᵒᵖ _ Q' _ modSop :=
    @IsSemisimpleRing.isSemisimpleModule Sᵐᵒᵖ _ Q' _ modSop hSop_ss
  have hQ'_coat : @IsCoatomic (Submodule Sᵐᵒᵖ Q') _ _ :=
    @IsSemisimpleModule.isCoatomic_submodule Sᵐᵒᵖ _ Q' _ modSop hQ'_ss
  obtain ⟨m', hm', _⟩ :=
    (@IsCoatomic.eq_top_or_exists_le_coatom _ _ _ hQ'_coat (⊥ : Submodule Sᵐᵒᵖ Q')).resolve_left
      bot_ne_top
  let m'_R : Submodule Rᵐᵒᵖ Q' :=
    { carrier := m'.carrier
      zero_mem' := m'.zero_mem'
      add_mem' := m'.add_mem'
      smul_mem' := fun r q' hq' ↦
        m'.smul_mem' (op (Ideal.Quotient.mk (Ring.jacobson R) (unop r))) hq' }
  have hm'_R_coat : IsCoatom m'_R := by
    refine ⟨fun htop ↦ hm'.1 (SetLike.ext fun q' ↦ ?_), fun K hlt ↦ ?_⟩
    · have hmem : q' ∈ m'_R := by rw [htop]; trivial
      exact ⟨fun _ ↦ trivial, fun _ ↦ hmem⟩
    · let K_S : Submodule Sᵐᵒᵖ Q' :=
        { carrier := K.carrier
          zero_mem' := K.zero_mem'
          add_mem' := K.add_mem'
          smul_mem' := fun sop q' hq' ↦ by
            rcases sop with ⟨s⟩
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
            exact K.smul_mem' (op r) hq' }
      have htop_S := hm'.2 K_S hlt
      exact SetLike.ext fun q' ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        have hmem : q' ∈ K_S := by rw [htop_S]; trivial
        exact hmem⟩
  let π : M →ₗ[Rᵐᵒᵖ] Q' := JQ.mkQ.comp N.mkQ
  have hπ : Function.Surjective π := JQ.mkQ_surjective.comp N.mkQ_surjective
  have hm'_comap_coat : IsCoatom (m'_R.comap π) := by
    refine ⟨fun htop ↦ hm'_R_coat.1 ?_, fun K hlt ↦ ?_⟩
    · rw [← Submodule.map_comap_eq_of_surjective hπ m'_R, htop, Submodule.map_top,
        LinearMap.range_eq_top.mpr hπ]
    · have hle_map : m'_R ≤ Submodule.map π K := by
        rw [← Submodule.map_comap_eq_of_surjective hπ m'_R]
        exact Submodule.map_mono hlt.le
      have hlt_map : m'_R < Submodule.map π K := by
        refine lt_of_le_of_ne hle_map fun heq ↦ hlt.not_ge fun x hx ↦ ?_
        rw [Submodule.mem_comap, heq]
        exact Submodule.mem_map_of_mem hx
      have hmap_top : Submodule.map π K = ⊤ := hm'_R_coat.2 (Submodule.map π K) hlt_map
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hyK, hyx⟩ := (Submodule.mem_map.mp (hmap_top ▸ trivial : π x ∈ Submodule.map π K))
      have hdiff : x - y ∈ m'_R.comap π := by
        rw [Submodule.mem_comap, map_sub, hyx, sub_self]
        exact m'_R.zero_mem
      have hsum : y + (x - y) = x := add_sub_cancel y x
      rw [← hsum]
      exact K.add_mem hyK (hlt.le hdiff)
  refine ⟨m'_R.comap π, hm'_comap_coat, fun x hx ↦ ?_⟩
  rw [Submodule.mem_comap, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero N).mpr hx]
  exact m'_R.zero_mem

end BassAndPerfect

end Papers.arxiv_2408_07073
