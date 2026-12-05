module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Canonical Abelian Ideals $\mathfrak{i}(\mathfrak{g})$ and $\mathfrak{J}(\mathfrak{g})$

This module formalizes the upper and lower central series and Lemma 1.3
of R. García-Delgado, *Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017`), following
Kath and Olbrich (2006), Lemma 4.2.

For a Lie algebra `L` over a commutative ring `R`, we define the ascending (upper) central series
`Z_k(L)` (`upperCentralSeries R L k`) alongside Mathlib's descending (lower) central series
`L^k` (`LieModule.lowerCentralSeries R L L k`), together with the two canonical ideals
`idealI R L = ⨆ k, Z_k(L) ⊓ L^k` and `idealJ R L = ⨅ k, Z_k(L) ⊔ L^k`. When `L` is nilpotent, we
prove all four conclusions of Lemma 1.3:
1. `idealI R L ≤ idealJ R L`,
2. `idealJ R L = center R L ⊔ prefixSup (fun k ↦ Z_{k+1}(L) ⊓ L^k) (m - 1)` for some `m ≥ 1`,
3. `idealJ R L` is abelian and `[L, idealJ R L] ≤ idealI R L`,
4. when `L` is finite-dimensional over a field `𝔽` and carries an invariant metric `B`,
   `orthogonal B hinv (idealI 𝔽 L) = idealJ 𝔽 L`.

## Main declarations

* `Papers.arxiv_2409_09017.upperCentralSeries`: ascending central series `Z_k(L)`.
* `Papers.arxiv_2409_09017.idealI`: canonical ideal `∑_k (Z_k(L) ∩ L^k)`.
* `Papers.arxiv_2409_09017.idealJ`: canonical ideal `⋂_k (Z_k(L) + L^k)`.
* `Papers.arxiv_2409_09017.idealI_le_idealJ`: Lemma 1.3(i).
* `Papers.arxiv_2409_09017.idealJ_eq_sup_inf`: Lemma 1.3(ii).
* `Papers.arxiv_2409_09017.isLieAbelian_idealJ`, `Papers.arxiv_2409_09017.lie_idealJ_le_idealI`:
  Lemma 1.3(iii).
* `Papers.arxiv_2409_09017.orthogonal_idealI_eq_idealJ`: Lemma 1.3(iv).

## Source correspondence

* Section 1, equation (390) and Lemma 1.3: `upperCentralSeries`,
  `idealI`, `idealJ`, `idealI_le_idealJ`, `idealJ_eq_sup_inf`, `isLieAbelian_idealJ`,
  `lie_idealJ_le_idealI`, `orthogonal_idealI_eq_idealJ`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

open LieAlgebra LieSubmodule

section CentralSeriesCommRing

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Ascending (upper) central series `Z_0(L) = ⊥`, `Z_{k+1}(L) = π_k⁻¹(Z(L / Z_k(L)))`. -/
def upperCentralSeries : ℕ → LieIdeal R L
  | 0 => ⊥
  | k + 1 => (center R (L ⧸ upperCentralSeries k)).comap (upperCentralSeries k).mkQ

variable {R L}

@[simp]
theorem upperCentralSeries_zero : upperCentralSeries R L 0 = ⊥ := rfl

theorem mem_upperCentralSeries_succ_iff {k : ℕ} {x : L} :
    x ∈ upperCentralSeries R L (k + 1) ↔ ∀ y : L, ⁅y, x⁆ ∈ upperCentralSeries R L k := by
  change (upperCentralSeries R L k).mkQ x ∈ center R (L ⧸ upperCentralSeries R L k) ↔ _
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx y
    have hy := hx ((upperCentralSeries R L k).mkQ y)
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero] at hy
    exact hy
  · intro hx q
    obtain ⟨y, rfl⟩ := (upperCentralSeries R L k).surjective_mkQ q
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    exact hx y

@[simp]
theorem upperCentralSeries_one : upperCentralSeries R L 1 = center R L := by
  ext x
  rw [show (1 : ℕ) = 0 + 1 from rfl, mem_upperCentralSeries_succ_iff, upperCentralSeries_zero,
    LieModule.mem_maxTrivSubmodule]
  simp only [LieSubmodule.mem_bot]

theorem upperCentralSeries_mono : Monotone (upperCentralSeries R L) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    rw [mem_upperCentralSeries_succ_iff] at hx ⊢
    exact fun y ↦ ih (hx y)

private theorem lowerCentralSeries_antitone : Antitone (LieModule.lowerCentralSeries R L L) :=
  LieModule.antitone_lowerCentralSeries R L L

theorem lie_upperCentralSeries_succ_le (k : ℕ) :
    ⁅(⊤ : LieIdeal R L), upperCentralSeries R L (k + 1)⁆ ≤ upperCentralSeries R L k := by
  rw [LieSubmodule.lie_le_iff]
  intro y _ x hx
  exact (mem_upperCentralSeries_succ_iff.mp hx) y

private theorem lie_top_center_eq_bot :
    ⁅(⊤ : LieIdeal R L), center R L⁆ = ⊥ := by
  rw [_root_.eq_bot_iff, LieSubmodule.lie_le_iff]
  intro y _ x hx
  rw [LieSubmodule.mem_bot]
  exact (LieModule.mem_maxTrivSubmodule R L L _).mp hx y

private theorem bracket_bracket_le_sup (A B C : LieIdeal R L) :
    ⁅⁅A, B⁆, C⁆ ≤ ⁅A, ⁅B, C⁆⁆ ⊔ ⁅B, ⁅A, C⁆⁆ := by
  rw [LieSubmodule.lie_le_iff]
  intro u hu v hv
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  induction hu using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, ha, b, hb, rfl⟩
    have hjac : ⁅⁅a, b⁆, v⁆ = ⁅a, ⁅b, v⁆⁆ - ⁅b, ⁅a, v⁆⁆ :=
      eq_sub_of_add_eq (leibniz_lie a b v).symm
    rw [hjac]
    exact sub_mem
      (LieSubmodule.mem_sup_left (LieSubmodule.lie_mem_lie ha (LieSubmodule.lie_mem_lie hb hv)))
      (LieSubmodule.mem_sup_right (LieSubmodule.lie_mem_lie hb (LieSubmodule.lie_mem_lie ha hv)))
  | zero => simp
  | add u₁ u₂ _ _ ih1 ih2 => rw [add_lie]; exact add_mem ih1 ih2
  | smul r u₁ _ ih1 => rw [smul_lie]; exact Submodule.smul_mem _ r ih1

theorem lie_upperCentralSeries_lowerCentralSeries_le :
    ∀ (k j : ℕ),
      ⁅upperCentralSeries R L (j + k), LieModule.lowerCentralSeries R L L k⁆ ≤
        upperCentralSeries R L j
  | 0, j => by
    rw [Nat.add_zero, LieModule.lowerCentralSeries_zero, LieSubmodule.lie_comm]
    exact LieSubmodule.lie_le_right _ _
  | k + 1, j => by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_comm]
    have hidx : j + (k + 1) = j + 1 + k := by omega
    rw [hidx]
    calc ⁅⁅(⊤ : LieIdeal R L), LieModule.lowerCentralSeries R L L k⁆,
          upperCentralSeries R L (j + 1 + k)⁆
        ≤ ⁅(⊤ : LieIdeal R L),
            ⁅LieModule.lowerCentralSeries R L L k, upperCentralSeries R L (j + 1 + k)⁆⁆ ⊔
          ⁅LieModule.lowerCentralSeries R L L k,
            ⁅(⊤ : LieIdeal R L), upperCentralSeries R L (j + 1 + k)⁆⁆ :=
          bracket_bracket_le_sup _ _ _
      _ ≤ upperCentralSeries R L j := by
          refine sup_le ?_ ?_
          · have h1 := (LieSubmodule.mono_lie_right ⊤
              (lie_upperCentralSeries_lowerCentralSeries_le k (j + 1))).trans
              (lie_upperCentralSeries_succ_le j)
            rw [LieSubmodule.lie_comm (upperCentralSeries R L (j + 1 + k))] at h1
            exact h1
          · have hidx2 : j + 1 + k = j + k + 1 := by omega
            rw [hidx2]
            have hstep := LieSubmodule.mono_lie_right (LieModule.lowerCentralSeries R L L k)
              (lie_upperCentralSeries_succ_le (j + k))
            exact hstep.trans (by
              rw [LieSubmodule.lie_comm]
              exact lie_upperCentralSeries_lowerCentralSeries_le k j)

theorem lie_upperCentralSeries_lowerCentralSeries_eq_bot (k : ℕ) :
    ⁅upperCentralSeries R L k, LieModule.lowerCentralSeries R L L k⁆ = ⊥ := by
  simpa using lie_upperCentralSeries_lowerCentralSeries_le (R := R) (L := L) k 0

private theorem lie_upperCentralSeries_add_one_lowerCentralSeries_le :
    ∀ (k j : ℕ),
      ⁅upperCentralSeries R L (j + 1 + k), LieModule.lowerCentralSeries R L L k⁆ ≤
        upperCentralSeries R L j
  | 0, j => by
    rw [Nat.add_zero, LieModule.lowerCentralSeries_zero, LieSubmodule.lie_comm]
    exact lie_upperCentralSeries_succ_le j
  | k + 1, j => by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_comm]
    have hidx : j + 1 + (k + 1) = (j + 1) + 1 + k := by omega
    rw [hidx]
    calc ⁅⁅(⊤ : LieIdeal R L), LieModule.lowerCentralSeries R L L k⁆,
          upperCentralSeries R L ((j + 1) + 1 + k)⁆
        ≤ ⁅(⊤ : LieIdeal R L),
            ⁅LieModule.lowerCentralSeries R L L k, upperCentralSeries R L ((j + 1) + 1 + k)⁆⁆ ⊔
          ⁅LieModule.lowerCentralSeries R L L k,
            ⁅(⊤ : LieIdeal R L), upperCentralSeries R L ((j + 1) + 1 + k)⁆⁆ :=
          bracket_bracket_le_sup _ _ _
      _ ≤ upperCentralSeries R L j := by
          refine sup_le ?_ ?_
          · have h1 := (LieSubmodule.mono_lie_right ⊤
              (lie_upperCentralSeries_add_one_lowerCentralSeries_le k (j + 1))).trans
              (lie_upperCentralSeries_succ_le j)
            rw [LieSubmodule.lie_comm (upperCentralSeries R L ((j + 1) + 1 + k))] at h1
            exact h1
          · have hidx2 : (j + 1) + 1 + k = j + 1 + k + 1 := by omega
            rw [hidx2]
            have hstep := LieSubmodule.mono_lie_right (LieModule.lowerCentralSeries R L L k)
              (lie_upperCentralSeries_succ_le (j + 1 + k))
            exact hstep.trans (by
              rw [LieSubmodule.lie_comm]
              exact lie_upperCentralSeries_add_one_lowerCentralSeries_le k j)

theorem lie_upperCentralSeries_succ_lowerCentralSeries_eq_bot (k : ℕ) :
    ⁅upperCentralSeries R L (k + 1), LieModule.lowerCentralSeries R L L k⁆ = ⊥ := by
  have h := lie_upperCentralSeries_add_one_lowerCentralSeries_le (R := R) (L := L) k 0
  rw [Nat.zero_add, Nat.add_comm 1 k, upperCentralSeries_zero, _root_.le_bot_iff] at h
  exact h

theorem lowerCentralSeries_eq_bot_imp_upperCentralSeries_eq_top {n : ℕ}
    (hn : LieModule.lowerCentralSeries R L L n = ⊥) :
    upperCentralSeries R L n = ⊤ := by
  suffices ∀ k ≤ n, LieModule.lowerCentralSeries R L L (n - k) ≤ upperCentralSeries R L k by
    have h := this n le_rfl
    simpa [LieModule.lowerCentralSeries_zero] using h
  intro k hk
  induction k with
  | zero => simp [hn]
  | succ k ih =>
    intro x hx
    rw [mem_upperCentralSeries_succ_iff]
    intro y
    apply ih (Nat.le_of_succ_le hk)
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hx

theorem exists_lowerCentralSeries_eq_bot_and_upperCentralSeries_eq_top
    [LieModule.IsNilpotent L L] :
    ∃ m : ℕ, 1 ≤ m ∧
      LieModule.lowerCentralSeries R L L m = ⊥ ∧
      upperCentralSeries R L m = ⊤ := by
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent R L L
  refine ⟨n + 1, Nat.le_add_left 1 n, ?_, ?_⟩
  · exact le_bot_iff.mp ((lowerCentralSeries_antitone (Nat.le_succ n)).trans hn.le)
  · exact lowerCentralSeries_eq_bot_imp_upperCentralSeries_eq_top
      (le_bot_iff.mp ((lowerCentralSeries_antitone (Nat.le_succ n)).trans hn.le))

variable (R L)

/-- The canonical ideal `i(L) = ∑_{k ∈ ℕ} (Z_k(L) ∩ L^k)` of a Lie algebra `L`. -/
def idealI : LieIdeal R L :=
  ⨆ k : ℕ, upperCentralSeries R L k ⊓ LieModule.lowerCentralSeries R L L k

/-- The canonical ideal `J(L) = ⋂_{k ∈ ℕ} (Z_k(L) + L^k)` of a Lie algebra `L`. -/
def idealJ : LieIdeal R L :=
  ⨅ k : ℕ, upperCentralSeries R L k ⊔ LieModule.lowerCentralSeries R L L k

variable {R L}

@[simp]
theorem mem_idealJ_iff {x : L} :
    x ∈ idealJ R L ↔ ∀ k : ℕ, x ∈ upperCentralSeries R L k ⊔ LieModule.lowerCentralSeries R L L k :=
  LieSubmodule.mem_iInf _

theorem idealI_def :
    idealI R L = ⨆ k : ℕ, upperCentralSeries R L k ⊓ LieModule.lowerCentralSeries R L L k := rfl

/-- **Lemma 1.3(i)**: `i(L) ≤ J(L)`. -/
theorem idealI_le_idealJ : idealI R L ≤ idealJ R L := by
  refine iSup_le fun j ↦ le_iInf fun k ↦ ?_
  rcases le_total j k with hjk | hkj
  · exact inf_le_of_left_le ((upperCentralSeries_mono hjk).trans le_sup_left)
  · exact inf_le_of_right_le ((lowerCentralSeries_antitone hkj).trans le_sup_right)

private def prefixInf (f : ℕ → LieIdeal R L) : ℕ → LieIdeal R L
  | 0 => f 0
  | r + 1 => prefixInf f r ⊓ f (r + 1)

private theorem mem_prefixInf_iff (f : ℕ → LieIdeal R L) (r : ℕ) (x : L) :
    x ∈ prefixInf f r ↔ ∀ k ≤ r, x ∈ f k := by
  induction r with
  | zero =>
    simp [prefixInf]
  | succ r ih =>
    simp only [prefixInf, LieSubmodule.mem_inf, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.of_le_succ hk with hkr | rfl
      · exact h1 k hkr
      · exact h2
    · intro h
      exact ⟨fun k hkr ↦ h k (Nat.le_succ_of_le hkr), h (r + 1) le_rfl⟩

/-- Finite cumulative supremum `∑_{k=1}^{r} f(k)` of Lie ideals. -/
def prefixSup (f : ℕ → LieIdeal R L) : ℕ → LieIdeal R L
  | 0 => ⊥
  | r + 1 => prefixSup f r ⊔ f (r + 1)

private theorem prefixSup_le (f : ℕ → LieIdeal R L) (r : ℕ) {M : LieIdeal R L}
    (h : ∀ k, 1 ≤ k → k ≤ r → f k ≤ M) :
    prefixSup f r ≤ M := by
  induction r with
  | zero => simp [prefixSup]
  | succ r ih =>
    simp only [prefixSup]
    refine sup_le ?_ (h (r + 1) (Nat.le_add_left 1 r) le_rfl)
    exact ih fun k hk1 hkr ↦ h k hk1 (Nat.le_succ_of_le hkr)

private theorem prefixInf_upper_sup_lower_eq (r : ℕ) :
    prefixInf (fun k ↦ upperCentralSeries R L k ⊔ LieModule.lowerCentralSeries R L L k) r =
      center R L ⊔
        prefixSup (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k)
          (r - 1) ⊔
        LieModule.lowerCentralSeries R L L r := by
  induction r with
  | zero =>
    simp [prefixInf, prefixSup, LieModule.lowerCentralSeries_zero]
  | succ r ih =>
    rw [prefixInf, ih]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [prefixSup, LieModule.lowerCentralSeries_zero]
    · have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
      set A := center R L ⊔
        prefixSup (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k)
          (r - 1)
      have hA_le : A ≤ upperCentralSeries R L (r + 1) := by
        refine sup_le ?_ ?_
        · rw [← upperCentralSeries_one]
          exact upperCentralSeries_mono (by omega)
        · refine prefixSup_le _ (r - 1) fun k _ hkr ↦ ?_
          exact inf_le_of_left_le (upperCentralSeries_mono (by omega))
      have hL_le : LieModule.lowerCentralSeries R L L (r + 1) ≤
          LieModule.lowerCentralSeries R L L r :=
        lowerCentralSeries_antitone (Nat.le_succ r)
      have hmod1 : (A ⊔ LieModule.lowerCentralSeries R L L r) ⊓
          (upperCentralSeries R L (r + 1) ⊔ LieModule.lowerCentralSeries R L L (r + 1)) =
          A ⊔ (LieModule.lowerCentralSeries R L L r ⊓
            (upperCentralSeries R L (r + 1) ⊔ LieModule.lowerCentralSeries R L L (r + 1))) :=
        sup_inf_assoc_of_le _ (hA_le.trans le_sup_left)
      have hmod2 : LieModule.lowerCentralSeries R L L r ⊓
          (upperCentralSeries R L (r + 1) ⊔ LieModule.lowerCentralSeries R L L (r + 1)) =
          (LieModule.lowerCentralSeries R L L r ⊓ upperCentralSeries R L (r + 1)) ⊔
            LieModule.lowerCentralSeries R L L (r + 1) := by
        rw [inf_comm, sup_comm (upperCentralSeries R L (r + 1)),
          sup_inf_assoc_of_le _ hL_le, sup_comm, inf_comm]
      rw [hmod1, hmod2, inf_comm (LieModule.lowerCentralSeries R L L r), ← sup_assoc]
      congr 1
      have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
      rw [hsub, prefixSup, ← sup_assoc, hr1]

/-- **Lemma 1.3(ii)**: For a nilpotent Lie algebra `L`, there exists `m ≥ 1` such that
`J(L) = Z(L) + ∑_{k=1}^{m-1} (Z_{k+1}(L) ∩ L^k)`. -/
theorem idealJ_eq_sup_inf [LieModule.IsNilpotent L L] :
    ∃ m : ℕ, 1 ≤ m ∧
      idealJ R L =
        center R L ⊔
          prefixSup
            (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k)
            (m - 1) := by
  obtain ⟨m, hm1, hmL, hmZ⟩ :=
    exists_lowerCentralSeries_eq_bot_and_upperCentralSeries_eq_top (R := R) (L := L)
  refine ⟨m, hm1, ?_⟩
  have hJ : idealJ R L =
      prefixInf (fun k ↦ upperCentralSeries R L k ⊔ LieModule.lowerCentralSeries R L L k) m := by
    ext x
    rw [idealJ, LieSubmodule.mem_iInf, mem_prefixInf_iff]
    constructor
    · intro hx k _
      exact hx k
    · intro hx k
      rcases le_total k m with hkm | hmk
      · exact hx k hkm
      · have htop : upperCentralSeries R L k ⊔ LieModule.lowerCentralSeries R L L k = ⊤ :=
          eq_top_iff.mpr (hmZ.symm.le.trans ((upperCentralSeries_mono hmk).trans le_sup_left))
        rw [htop]
        exact LieSubmodule.mem_top x
  rw [hJ, prefixInf_upper_sup_lower_eq m, hmL, sup_bot_eq]

/-- **Lemma 1.3(iii)(a)**: For a nilpotent Lie algebra `L`, `J(L)` is abelian. -/
theorem isLieAbelian_idealJ [LieModule.IsNilpotent L L] : IsLieAbelian (idealJ R L) := by
  obtain ⟨m, _, hm⟩ := idealJ_eq_sup_inf (R := R) (L := L)
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  ext
  change ⁅x, y⁆ = 0
  have hterm_ab : ∀ r : ℕ, ∀ u ∈ prefixSup
      (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k) r,
      ∀ v ∈ prefixSup
        (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k) r,
      ⁅u, v⁆ = 0 := by
    intro r
    induction r with
    | zero =>
      intro u hu _ _
      simp only [prefixSup, LieSubmodule.mem_bot] at hu
      rw [hu, zero_lie]
    | succ r ih =>
      intro u hu v hv
      simp only [prefixSup, LieSubmodule.mem_sup] at hu hv
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
      rw [add_lie, lie_add, lie_add, ih u₁ hu₁ v₁ hv₁]
      have h12 : ⁅u₁, v₂⁆ = 0 := by
        have hle : u₁ ∈ upperCentralSeries R L (r + 1 + 1) := prefixSup_le
          (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k) r
          (fun k _ hkr ↦ inf_le_of_left_le (upperCentralSeries_mono (by omega))) hu₁
        have hmem : ⁅u₁, v₂⁆ ∈
            ⁅upperCentralSeries R L (r + 1 + 1), LieModule.lowerCentralSeries R L L (r + 1)⁆ :=
          LieSubmodule.lie_mem_lie hle hv₂.2
        rw [lie_upperCentralSeries_succ_lowerCentralSeries_eq_bot (r + 1),
          LieSubmodule.mem_bot] at hmem
        exact hmem
      have h21 : ⁅u₂, v₁⁆ = 0 := by
        have hle : v₁ ∈ upperCentralSeries R L (r + 1 + 1) := prefixSup_le
          (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k) r
          (fun k _ hkr ↦ inf_le_of_left_le (upperCentralSeries_mono (by omega))) hv₁
        have hmem : ⁅v₁, u₂⁆ ∈
            ⁅upperCentralSeries R L (r + 1 + 1), LieModule.lowerCentralSeries R L L (r + 1)⁆ :=
          LieSubmodule.lie_mem_lie hle hu₂.2
        rw [lie_upperCentralSeries_succ_lowerCentralSeries_eq_bot (r + 1),
          LieSubmodule.mem_bot] at hmem
        rw [← neg_eq_zero, lie_skew, hmem]
      have h22 : ⁅u₂, v₂⁆ = 0 := by
        have hmem : ⁅u₂, v₂⁆ ∈
            ⁅upperCentralSeries R L (r + 1 + 1), LieModule.lowerCentralSeries R L L (r + 1)⁆ :=
          LieSubmodule.lie_mem_lie hu₂.1 hv₂.2
        rw [lie_upperCentralSeries_succ_lowerCentralSeries_eq_bot (r + 1),
          LieSubmodule.mem_bot] at hmem
        exact hmem
      rw [h12, h21, h22, add_zero, zero_add]
  rw [hm, LieSubmodule.mem_sup] at hx hy
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
  have hc1 : ∀ z : L, ⁅x₁, z⁆ = 0 := fun z ↦ by
    rw [← neg_eq_zero, lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).mp hx₁ z]
  have hc2 : ∀ z : L, ⁅z, y₁⁆ = 0 := fun z ↦
    (LieModule.mem_maxTrivSubmodule R L L _).mp hy₁ z
  rw [add_lie, lie_add, lie_add, hc1 y₁, hc1 y₂, hc2 x₂, hterm_ab (m - 1) x₂ hx₂ y₂ hy₂]
  simp

/-- **Lemma 1.3(iii)(b)**: For a nilpotent Lie algebra `L`, `[L, J(L)] ≤ i(L)`. -/
theorem lie_idealJ_le_idealI [LieModule.IsNilpotent L L] :
    ⁅(⊤ : LieIdeal R L), idealJ R L⁆ ≤ idealI R L := by
  obtain ⟨m, _, hm⟩ := idealJ_eq_sup_inf (R := R) (L := L)
  rw [LieSubmodule.lie_le_iff]
  intro x _ y hy
  rw [hm, LieSubmodule.mem_sup] at hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
  rw [lie_add, (LieModule.mem_maxTrivSubmodule R L L _).mp hy₁ x, zero_add]
  have hstep : ∀ r : ℕ, ∀ v ∈ prefixSup
      (fun k ↦ upperCentralSeries R L (k + 1) ⊓ LieModule.lowerCentralSeries R L L k) r,
      ⁅x, v⁆ ∈ idealI R L := by
    intro r
    induction r with
    | zero =>
      intro v hv
      simp only [prefixSup, LieSubmodule.mem_bot] at hv
      rw [hv, lie_zero]
      exact zero_mem _
    | succ r ih =>
      intro v hv
      simp only [prefixSup, LieSubmodule.mem_sup] at hv
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hv
      rw [lie_add]
      refine add_mem (ih v₁ hv₁) ?_
      have hZ : ⁅x, v₂⁆ ∈ upperCentralSeries R L (r + 1 + 1) :=
        upperCentralSeries_mono (Nat.le_succ _) (mem_upperCentralSeries_succ_iff.mp hv₂.1 x)
      have hL : ⁅x, v₂⁆ ∈ LieModule.lowerCentralSeries R L L (r + 1 + 1) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hv₂.2
      exact LieSubmodule.mem_iSup_of_mem (r + 1 + 1) ⟨hZ, hL⟩
  exact hstep (m - 1) y₂ hy₂

end CentralSeriesCommRing

section CentralSeriesField

variable {𝔽 L : Type*} [Field 𝔽] [LieRing L] [LieAlgebra 𝔽 L] [FiniteDimensional 𝔽 L]

omit [FiniteDimensional 𝔽 L] in
theorem orthogonal_lowerCentralSeries_eq_upperCentralSeries
    (B : LinearMap.BilinForm 𝔽 L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L) (k : ℕ) :
    LieAlgebra.InvariantForm.orthogonal B hinv (LieModule.lowerCentralSeries 𝔽 L L k) =
      upperCentralSeries 𝔽 L k := by
  induction k with
  | zero =>
    ext x
    simp only [LieModule.lowerCentralSeries_zero, upperCentralSeries_zero,
      LieAlgebra.InvariantForm.mem_orthogonal, LieSubmodule.mem_top, forall_true_left,
      LieSubmodule.mem_bot]
    exact ⟨fun hx ↦ hB.2 x hx, fun hx ↦ hx ▸ fun _ ↦ map_zero _⟩
  | succ k ih =>
    ext x
    rw [LieAlgebra.InvariantForm.mem_orthogonal, mem_upperCentralSeries_succ_iff,
      LieModule.lowerCentralSeries_succ]
    constructor
    · intro hx y
      rw [← ih, LieAlgebra.InvariantForm.mem_orthogonal]
      intro z hz
      have hyz : ⁅y, z⁆ ∈ ⁅(⊤ : LieIdeal 𝔽 L), LieModule.lowerCentralSeries 𝔽 L L k⁆ :=
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hz
      have h0 := hx ⁅y, z⁆ hyz
      rw [hinv y z x, neg_eq_zero] at h0
      exact h0
    · intro hx w hw
      let Ox : LieIdeal 𝔽 L :=
        LieAlgebra.InvariantForm.orthogonal B hinv (LieSubmodule.lieSpan 𝔽 L ({x} : Set L))
      have hspan_le : LieSubmodule.lieSpan 𝔽 L ({x} : Set L) ≤ upperCentralSeries 𝔽 L (k + 1) :=
        LieSubmodule.lieSpan_le.mpr
          (Set.singleton_subset_iff.mpr (mem_upperCentralSeries_succ_iff.mpr hx))
      have hle : ⁅(⊤ : LieIdeal 𝔽 L), LieModule.lowerCentralSeries 𝔽 L L k⁆ ≤ Ox := by
        rw [LieSubmodule.lie_le_iff]
        intro y _ z hz
        rw [LieAlgebra.InvariantForm.mem_orthogonal]
        intro u hu
        have hu' : ⁅y, u⁆ ∈ upperCentralSeries 𝔽 L k :=
          mem_upperCentralSeries_succ_iff.mp (hspan_le hu) y
        rw [← ih, LieAlgebra.InvariantForm.mem_orthogonal] at hu'
        have h0 := (hsymm.eq ⁅y, u⁆ z).trans (hu' z hz)
        rw [hinv y u z, neg_eq_zero] at h0
        exact h0
      have hx_mem : x ∈ LieSubmodule.lieSpan 𝔽 L ({x} : Set L) :=
        LieSubmodule.subset_lieSpan (Set.mem_singleton x)
      have hxw := (LieAlgebra.InvariantForm.mem_orthogonal B hinv _ _).mp (hle hw) x hx_mem
      exact (hsymm.eq w x).trans hxw

private theorem orthogonal_orthogonal_ideal
    (B : LinearMap.BilinForm 𝔽 L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L) (N : LieIdeal 𝔽 L) :
    LieAlgebra.InvariantForm.orthogonal B hinv
      (LieAlgebra.InvariantForm.orthogonal B hinv N) = N := by
  ext x
  have h := LinearMap.BilinForm.orthogonal_orthogonal hB hsymm.isRefl (W := N.toSubmodule)
  have hmem : x ∈ B.orthogonal (B.orthogonal N.toSubmodule) ↔ x ∈ N.toSubmodule := by
    rw [h]
  simpa only [LieAlgebra.InvariantForm.mem_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff,
    LieSubmodule.mem_toSubmodule] using hmem

theorem orthogonal_upperCentralSeries_eq_lowerCentralSeries
    (B : LinearMap.BilinForm 𝔽 L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L) (k : ℕ) :
    LieAlgebra.InvariantForm.orthogonal B hinv (upperCentralSeries 𝔽 L k) =
      LieModule.lowerCentralSeries 𝔽 L L k := by
  rw [← orthogonal_lowerCentralSeries_eq_upperCentralSeries B hB hsymm hinv k]
  exact orthogonal_orthogonal_ideal B hB hsymm hinv _

omit [FiniteDimensional 𝔽 L] in
private theorem orthogonal_sup_ideal
    (B : LinearMap.BilinForm 𝔽 L) (hinv : B.lieInvariant L) (A C : LieIdeal 𝔽 L) :
    LieAlgebra.InvariantForm.orthogonal B hinv (A ⊔ C) =
      LieAlgebra.InvariantForm.orthogonal B hinv A ⊓
        LieAlgebra.InvariantForm.orthogonal B hinv C := by
  ext x
  simp only [LieAlgebra.InvariantForm.mem_orthogonal, LieSubmodule.mem_sup,
    LieSubmodule.mem_inf]
  constructor
  · intro hx
    exact ⟨fun a ha ↦ hx a ⟨a, ha, 0, zero_mem C, add_zero a⟩,
      fun c hc ↦ hx c ⟨0, zero_mem A, c, hc, zero_add c⟩⟩
  · rintro ⟨hxA, hxC⟩ _ ⟨a, ha, c, hc, rfl⟩
    rw [map_add, LinearMap.add_apply, hxA a ha, hxC c hc, add_zero]

private theorem orthogonal_inf_ideal
    (B : LinearMap.BilinForm 𝔽 L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L) (A C : LieIdeal 𝔽 L) :
    LieAlgebra.InvariantForm.orthogonal B hinv (A ⊓ C) =
      LieAlgebra.InvariantForm.orthogonal B hinv A ⊔
        LieAlgebra.InvariantForm.orthogonal B hinv C := by
  apply_fun LieAlgebra.InvariantForm.orthogonal B hinv using fun X Y h ↦ by
    rw [← orthogonal_orthogonal_ideal B hB hsymm hinv X,
      ← orthogonal_orthogonal_ideal B hB hsymm hinv Y, h]
  rw [orthogonal_orthogonal_ideal B hB hsymm hinv, orthogonal_sup_ideal,
    orthogonal_orthogonal_ideal B hB hsymm hinv, orthogonal_orthogonal_ideal B hB hsymm hinv]

/-- **Lemma 1.3(iv)**: If a finite-dimensional Lie algebra `L` (in particular, a nilpotent
one) admits an invariant metric `B`, then `i(L)^⊥ = J(L)`. -/
theorem orthogonal_idealI_eq_idealJ
    (B : LinearMap.BilinForm 𝔽 L) (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant L) :
    LieAlgebra.InvariantForm.orthogonal B hinv (idealI 𝔽 L) = idealJ 𝔽 L := by
  ext x
  simp only [idealI, idealJ, LieAlgebra.InvariantForm.mem_orthogonal, LieSubmodule.mem_iInf]
  constructor
  · intro hx k
    have hk : x ∈ LieAlgebra.InvariantForm.orthogonal B hinv
        (upperCentralSeries 𝔽 L k ⊓ LieModule.lowerCentralSeries 𝔽 L L k) := by
      rw [LieAlgebra.InvariantForm.mem_orthogonal]
      intro z hz
      exact hx z (LieSubmodule.mem_iSup_of_mem k hz)
    rw [orthogonal_inf_ideal B hB hsymm hinv,
      orthogonal_upperCentralSeries_eq_lowerCentralSeries B hB hsymm hinv k,
      orthogonal_lowerCentralSeries_eq_upperCentralSeries B hB hsymm hinv k, sup_comm] at hk
    exact hk
  · intro hx z hz
    suffices ∀ w ∈ ⨆ k, upperCentralSeries 𝔽 L k ⊓ LieModule.lowerCentralSeries 𝔽 L L k,
        B w x = 0 from this z hz
    intro w hw
    refine LieSubmodule.iSup_induction
      (fun k ↦ upperCentralSeries 𝔽 L k ⊓ LieModule.lowerCentralSeries 𝔽 L L k)
      (motive := fun w ↦ B w x = 0)
      hw (fun k u hu ↦ ?_)
      (by simp only [map_zero, LinearMap.zero_apply])
      (fun a b iha ihb ↦ by rw [map_add, LinearMap.add_apply, iha, ihb, add_zero])
    have hxk : x ∈ LieAlgebra.InvariantForm.orthogonal B hinv
        (upperCentralSeries 𝔽 L k ⊓ LieModule.lowerCentralSeries 𝔽 L L k) := by
      rw [orthogonal_inf_ideal B hB hsymm hinv,
        orthogonal_upperCentralSeries_eq_lowerCentralSeries B hB hsymm hinv k,
        orthogonal_lowerCentralSeries_eq_upperCentralSeries B hB hsymm hinv k, sup_comm]
      exact hx k
    exact (LieAlgebra.InvariantForm.mem_orthogonal B hinv _ _).mp hxk u hu

end CentralSeriesField

end Papers.arxiv_2409_09017
