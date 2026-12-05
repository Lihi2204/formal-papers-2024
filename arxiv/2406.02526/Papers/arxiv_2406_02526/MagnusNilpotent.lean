module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02526.CulturedSets
public import Papers.arxiv_2406_02526.LyndonShirshovWitt
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.GroupTheory.Commutator.GradedLie
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Lie.Free.Grading

/-!
# The Free Nilpotent Group, Magnus's Theorem, and the Mal'cev Basis

This module formalizes the group-theoretic and Lie-algebraic setup of §7 of Part II of
S. S. Podkorytov, *Homotopy similarity of maps. Maps of the circle* (`arXiv:2406.02526`), under
standard Lean axioms:

1. **The free nilpotent group $\mathscr{N}$ and Magnus homomorphism $\rho : \mathscr{N} \to
   \mathscr{U}$**: `FreeNilpotentGroup n r`, `freeNilpotentMk`, `freeNilpotentGen`,
   `freeNilpotentLCS`, `magnusHom`, and graded leading-part homomorphisms `magnusGradedHom`.
2. **Magnus's lower central theorem and torsion-freeness**: building on the Chen–Fox–Lyndon /
   Shirshov–Witt basis in `LyndonShirshovWitt.lean`, exact preimage
   $\rho^{-1}(\mathscr{U}^{(s)}) = \mathscr{N}^{(s)}$ (`magnus_preimage_jetFiltration`),
   injectivity of $\rho$ and $\sigma^{(s)}$, and torsion-freeness of $\mathscr{N}$ and its lower
   central factors.
3. **Adapted Mal'cev filtration and basis of $\mathscr{N}$**: the refined normal cyclic filtration
   $\mathscr{N} = \mathscr{N}^0 \supseteq \cdots \supseteq \mathscr{N}^q = 1$ (`malcevFiltration`),
   weights $1 \le s_0 \le \cdots \le s_{q-1} \le r$ (`malcevWeight`) starting with $n$ ones,
   basis elements $b_j \in \mathscr{N}^j$ (`malcevBasisElem`) starting with the canonical
   generators $\bar{Z}_i$, bijective tail-coordinate maps $\beta^j : \mathbb{Z}^{q-j} \to
   \mathscr{N}^j$ (`malcevTailCoord`), and $\mathbb{Q}$-linear independence of
   $\sigma^{(s_j)}(\bar{b}_j)$ together with dual coordinate functionals $\phi_j :
   \boldsymbol{A}_{s_j} \to_{\mathbb{Q}} \mathbb{Q}$ (`exists_dual_functional_malcevBasis`).

## Main declarations

- `FreeNilpotentGroup`, `freeNilpotentMk`, `freeNilpotentGen`, `freeNilpotentLCS`, `magnusHom`,
  `jetLeadingPart`, `magnusGradedHom`
- `magnus_preimage_jetFiltration`, `magnusGradedHom_injective`, `magnusHom_injective`,
  `isMulTorsionFree_freeNilpotentFactor`, `isMulTorsionFree_freeNilpotentGroup`
- `malcevRank`, `malcevWeight`, `malcevFiltration`, `malcevBasisElem`, `malcevTailCoord`,
  `linearIndependent_malcevBasis_leadingPart`, `exists_dual_functional_malcevBasis`

## Source correspondence

- §7 of `sim-1.tex` (lines 1190–1319).

## Formalization Notes

None.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement DirectSum

namespace Papers.arxiv_2406_02526

/-! ### 1. The Free Nilpotent Group and Magnus Homomorphism -/

section FreeNilpotentSetup

/-- The free nilpotent group $\mathscr{N} = \mathscr{F} / \gamma^{r+1}\mathscr{F}$ of rank $n$ and
class $r$, where Mathlib's $0$-indexed `lowerCentralSeries r` corresponds to the paper's
$1$-indexed $\gamma^{r+1}\mathscr{F}$. -/
abbrev FreeNilpotentGroup (n r : ℕ) : Type :=
  FreeGroup (Fin n) ⧸ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries r

/-- Quotient projection $\mathscr{F} \twoheadrightarrow \mathscr{N}$. -/
def freeNilpotentMk (n r : ℕ) : FreeGroup (Fin n) →* FreeNilpotentGroup n r :=
  QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries r)

theorem freeNilpotentMk_def (n r : ℕ) :
    freeNilpotentMk n r =
      QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries r) := rfl

/-- Canonical generator $\bar{Z}_i \in \mathscr{N}$. -/
def freeNilpotentGen (n r : ℕ) (i : Fin n) : FreeNilpotentGroup n r :=
  freeNilpotentMk n r (FreeGroup.of i)

@[simp] theorem freeNilpotentGen_def (n r : ℕ) (i : Fin n) :
    freeNilpotentGen n r i = freeNilpotentMk n r (FreeGroup.of i) := rfl

theorem freeNilpotentMk_surjective (n r : ℕ) : Function.Surjective (freeNilpotentMk n r) :=
  QuotientGroup.mk'_surjective _

scoped instance instFGFreeNilpotentGroup (n r : ℕ) : Group.FG (FreeNilpotentGroup n r) := by
  have _ : Group.FG (FreeGroup (Fin n)) :=
    Group.fg_iff.mpr ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of (Fin n),
      Set.finite_range _⟩
  exact Group.fg_of_surjective (freeNilpotentMk_surjective n r)

/-- The $1$-indexed lower central subgroup $\mathscr{N}^{(s)} = \gamma^s \mathscr{N}$ (with
$\mathscr{N}^{(0)} = \mathscr{N}$). -/
def freeNilpotentLCS (n r s : ℕ) : Subgroup (FreeNilpotentGroup n r) :=
  (⊤ : Subgroup (FreeNilpotentGroup n r)).lowerCentralSeries (s - 1)

theorem freeNilpotentLCS_def (n r s : ℕ) :
    freeNilpotentLCS n r s = (⊤ : Subgroup (FreeNilpotentGroup n r)).lowerCentralSeries (s - 1) :=
  rfl

@[simp] theorem freeNilpotentLCS_zero (n r : ℕ) : freeNilpotentLCS n r 0 = ⊤ := by
  simp [freeNilpotentLCS]

@[simp] theorem freeNilpotentLCS_one (n r : ℕ) : freeNilpotentLCS n r 1 = ⊤ := by
  simp [freeNilpotentLCS]

theorem freeNilpotentLCS_succ_of_pos (n r : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    freeNilpotentLCS n r (s + 1) = ⁅freeNilpotentLCS n r s, ⊤⁆ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨k, rfl⟩
  simp [freeNilpotentLCS, Subgroup.lowerCentralSeries_succ]

theorem freeNilpotentLCS_antitone (n r : ℕ) : Antitone (freeNilpotentLCS n r) :=
  fun _ _ hst ↦ (⊤ : Subgroup (FreeNilpotentGroup n r)).lowerCentralSeries_antitone (by omega)

instance instNormalFreeNilpotentLCS (n r s : ℕ) : (freeNilpotentLCS n r s).Normal := by
  rw [freeNilpotentLCS]; infer_instance

theorem map_freeNilpotentMk_lowerCentralSeries (n r k : ℕ) :
    ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k).map (freeNilpotentMk n r) =
      (⊤ : Subgroup (FreeNilpotentGroup n r)).lowerCentralSeries k := by
  induction k with
  | zero => simp [Subgroup.map_top_of_surjective _ (freeNilpotentMk_surjective n r)]
  | succ k ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator, ih,
      Subgroup.map_top_of_surjective _ (freeNilpotentMk_surjective n r),
      Subgroup.lowerCentralSeries_succ]

@[scoped simp] theorem lowerCentralSeries_freeNilpotentGroup_eq_bot (n r : ℕ) :
    (⊤ : Subgroup (FreeNilpotentGroup n r)).lowerCentralSeries r = ⊥ := by
  rw [← map_freeNilpotentMk_lowerCentralSeries n r r, freeNilpotentMk,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

@[simp] theorem freeNilpotentLCS_eq_bot_of_gt (n r : ℕ) {s : ℕ} (hs : r < s) :
    freeNilpotentLCS n r s = ⊥ := by
  rw [freeNilpotentLCS]
  have hle := (⊤ : Subgroup (FreeNilpotentGroup n r)).lowerCentralSeries_antitone
    (by omega : r ≤ s - 1)
  exact le_bot_iff.mp (hle.trans_eq (lowerCentralSeries_freeNilpotentGroup_eq_bot n r))

scoped instance instIsNilpotentFreeNilpotentGroup (n r : ℕ) :
    Group.IsNilpotent (FreeNilpotentGroup n r) :=
  nilpotent_iff_lowerCentralSeries.mpr ⟨r, lowerCentralSeries_freeNilpotentGroup_eq_bot n r⟩

/-- Universal lift of a homomorphism from `FreeGroup (Fin n)` into a group whose $r$-th lower
central subgroup vanishes. -/
def freeNilpotentLift {G : Type*} [Group G] (n r : ℕ) (f : Fin n → G)
    (hvan : (⊤ : Subgroup G).lowerCentralSeries r = ⊥) : FreeNilpotentGroup n r →* G :=
  QuotientGroup.lift _ (FreeGroup.lift f) fun w hw ↦ by
    have hmem : FreeGroup.lift f w ∈
        ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries r).map (FreeGroup.lift f) :=
      Subgroup.mem_map_of_mem _ hw
    have hle : ∀ k, ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries k).map
        (FreeGroup.lift f) ≤ (⊤ : Subgroup G).lowerCentralSeries k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator,
          Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mono ih le_top
    have hbot := hle r hmem
    rwa [hvan, Subgroup.mem_bot] at hbot

@[simp] theorem freeNilpotentLift_mk {G : Type*} [Group G] (n r : ℕ) (f : Fin n → G)
    (hvan : (⊤ : Subgroup G).lowerCentralSeries r = ⊥) (w : FreeGroup (Fin n)) :
    freeNilpotentLift n r f hvan (freeNilpotentMk n r w) = FreeGroup.lift f w := rfl

theorem freeNilpotentLift_gen {G : Type*} [Group G] (n r : ℕ) (f : Fin n → G)
    (hvan : (⊤ : Subgroup G).lowerCentralSeries r = ⊥) (i : Fin n) :
    freeNilpotentLift n r f hvan (freeNilpotentGen n r i) = f i := by
  rw [freeNilpotentGen_def, freeNilpotentLift_mk, FreeGroup.lift_apply_of]

/-- The Magnus homomorphism $\rho_{\mathscr{F}} : \mathscr{F} \to \mathscr{U}$ on the free group,
sending $Z_i \mapsto 1 + \bar{T}_i$. -/
noncomputable def freeMagnusHom (n r : ℕ) : FreeGroup (Fin n) →* JetGroup n r :=
  FreeGroup.lift (jetGen n r)

theorem freeMagnusHom_def (n r : ℕ) : freeMagnusHom n r = FreeGroup.lift (jetGen n r) := rfl

@[simp] theorem freeMagnusHom_of (n r : ℕ) (i : Fin n) :
    freeMagnusHom n r (FreeGroup.of i) = jetGen n r i :=
  FreeGroup.lift_apply_of

/-- The Magnus homomorphism $\rho : \mathscr{N} \to \mathscr{U}$ sending
$\bar{Z}_i \mapsto 1 + \bar{T}_i$. -/
noncomputable def magnusHom (n r : ℕ) : FreeNilpotentGroup n r →* JetGroup n r :=
  freeNilpotentLift n r (jetGen n r) (lowerCentralSeries_jetGroup_eq_bot n r)

theorem magnusHom_def (n r : ℕ) :
    magnusHom n r = freeNilpotentLift n r (jetGen n r) (lowerCentralSeries_jetGroup_eq_bot n r) :=
  rfl

@[simp] theorem magnusHom_mk (n r : ℕ) (w : FreeGroup (Fin n)) :
    magnusHom n r (freeNilpotentMk n r w) = freeMagnusHom n r w := rfl

theorem magnusHom_gen (n r : ℕ) (i : Fin n) :
    magnusHom n r (freeNilpotentGen n r i) = jetGen n r i :=
  freeNilpotentLift_gen n r (jetGen n r) _ i

theorem magnusHom_maps_lcs_to_jetFiltration (n r s : ℕ) :
    ∀ h ∈ freeNilpotentLCS n r s, magnusHom n r h ∈ jetFiltration n r s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · rcases Nat.exists_eq_succ_of_ne_zero hs0 with ⟨k, rfl⟩
    intro h hh
    have hmap : ∀ m, ((⊤ : Subgroup (FreeNilpotentGroup n r)).lowerCentralSeries m).map
        (magnusHom n r) ≤ (⊤ : Subgroup (JetGroup n r)).lowerCentralSeries m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.map_commutator,
          Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mono ih le_top
    exact lowerCentralSeries_jetGroup_le n r k (hmap k (Subgroup.mem_map_of_mem _ hh))

end FreeNilpotentSetup

/-! ### 2. Leading-Part Commutator Law, Magnus's Lower Central Theorem, and Torsion-Freeness -/

section MagnusTheoremAndTorsionFree

open PaperLib.Subgroup

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem truncMk_surjective (n r : ℕ) : Function.Surjective (truncMk n r) := by
  intro x
  refine ⟨∑ m : Fin (r + 1), (truncHomogeneousProj n r m.val (Nat.le_of_lt_succ m.isLt) x).1, ?_⟩
  apply truncFreeAlg_ext; intro w hw
  rw [truncWordCoeff_mk, map_sum, Finset.sum_eq_single ⟨w.toList.length, Nat.lt_succ_of_le hw⟩]
  · simp [freeAlgWordCoeff_truncHomogeneousProj]
  · intro m _ hm
    have hne : w.toList.length ≠ m.val := fun h ↦ hm (Fin.ext h.symm)
    simp [freeAlgWordCoeff_truncHomogeneousProj, hne]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Leading homogeneous part $(u - 1)^{(s)} \in \boldsymbol{A}_s$ of a jet $u \in \mathscr{U}$ for
$s \le r$. -/
noncomputable def jetLeadingPart (n r s : ℕ) (hs : s ≤ r) (u : JetGroup n r) :
    freeAlgHomogeneous n s :=
  truncHomogeneousProj n r s hs (u.val - 1)

theorem jetLeadingPart_def (n r s : ℕ) (hs : s ≤ r) (u : JetGroup n r) :
    jetLeadingPart n r s hs u = truncHomogeneousProj n r s hs (u.val - 1) := rfl

@[simp] theorem jetLeadingPart_one (n r s : ℕ) (hs : s ≤ r) :
    jetLeadingPart n r s hs 1 = 0 := by
  simp [jetLeadingPart]

theorem jetLeadingPart_mul_of_mem {n r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r)
    {u v : JetGroup n r} (hu : u ∈ jetFiltration n r s) (hv : v ∈ jetFiltration n r s) :
    jetLeadingPart n r s hsr (u * v) = jetLeadingPart n r s hsr u + jetLeadingPart n r s hsr v := by
  have hid : (u * v).val - 1 = (u.val - 1) + (v.val - 1) + (u.val - 1) * (v.val - 1) := by
    rw [JetGroup.val_mul]; noncomm_ring
  rw [jetLeadingPart, hid, map_add, map_add]
  have hprod0 : truncHomogeneousProj n r s hsr ((u.val - 1) * (v.val - 1)) = 0 := by
    ext1; apply freeAlg_ext; intro w
    rw [Submodule.coe_zero, map_zero, freeAlgWordCoeff_truncHomogeneousProj]
    split_ifs with hw
    · exact truncWordCoeff_mul_eq_zero_of_lt
        (mem_jetFiltration_iff.mp hu) (mem_jetFiltration_iff.mp hv) w (hw ▸ hsr) (by omega)
    · rfl
  rw [hprod0, add_zero]; rfl

@[simp] theorem jetLeadingPart_inv_of_mem {n r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r)
    {u : JetGroup n r} (hu : u ∈ jetFiltration n r s) :
    jetLeadingPart n r s hsr u⁻¹ = -jetLeadingPart n r s hsr u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← jetLeadingPart_mul_of_mem hs1 hsr (inv_mem hu) hu, inv_mul_cancel, jetLeadingPart_one]

@[simp] theorem jetLeadingPart_zpow_of_mem {n r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r)
    {u : JetGroup n r} (hu : u ∈ jetFiltration n r s) (z : ℤ) :
    jetLeadingPart n r s hsr (u ^ z) = (z : ℚ) • jetLeadingPart n r s hsr u := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, jetLeadingPart_mul_of_mem hs1 hsr (zpow_mem hu _) hu, ih,
      Int.cast_add, Int.cast_one, add_smul, one_smul]
  | pred k ih =>
    rw [zpow_sub_one, jetLeadingPart_mul_of_mem hs1 hsr (zpow_mem hu _) (inv_mem hu),
      jetLeadingPart_inv_of_mem hs1 hsr hu, ih, Int.cast_sub, Int.cast_one, sub_smul, one_smul,
      sub_eq_add_neg]

theorem jetLeadingPart_eq_zero_iff_mem_succ {n r s : ℕ} (hsr : s ≤ r)
    {u : JetGroup n r} (hu : u ∈ jetFiltration n r s) :
    jetLeadingPart n r s hsr u = 0 ↔ u ∈ jetFiltration n r (s + 1) := by
  rw [mem_jetFiltration_iff] at hu ⊢
  refine ⟨fun h0 w hw hlt ↦ ?_, fun hsucc ↦ ?_⟩
  · by_cases hws : w.toList.length < s
    · exact hu w hw hws
    · have heq : w.toList.length = s := by omega
      have hc := congrArg (freeAlgWordCoeff ℚ n w ∘ Subtype.val) h0
      simp only [Function.comp_apply, Submodule.coe_zero, map_zero, jetLeadingPart,
        freeAlgWordCoeff_truncHomogeneousProj] at hc
      split_ifs at hc
      exact hc
  · ext1; apply freeAlg_ext; intro w
    rw [Submodule.coe_zero, map_zero, jetLeadingPart, freeAlgWordCoeff_truncHomogeneousProj]
    split_ifs with hw
    · exact hsucc w (hw ▸ hsr) (by omega)
    · rfl

theorem jetLeadingPart_commutator {n r s t : ℕ} (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hst : s + t ≤ r)
    {u v : JetGroup n r} (hu : u ∈ jetFiltration n r s) (hv : v ∈ jetFiltration n r t) :
    (jetLeadingPart n r (s + t) hst ⁅u, v⁆).1 =
      (jetLeadingPart n r s (by omega) u).1 * (jetLeadingPart n r t (by omega) v).1 -
        (jetLeadingPart n r t (by omega) v).1 * (jetLeadingPart n r s (by omega) u).1 := by
  have hu' := mem_jetFiltration_iff.mp hu
  have hv' := mem_jetFiltration_iff.mp hv
  let d := (u.val - 1) * (v.val - 1) - (v.val - 1) * (u.val - 1)
  have hd_zero : ∀ (z : FreeMonoid (Fin n)) (hz : z.toList.length ≤ r),
      z.toList.length < s + t → truncWordCoeff n r z hz d = 0 := fun z hz hlt ↦ by
    dsimp [d]; rw [map_sub, truncWordCoeff_mul_eq_zero_of_lt hu' hv' z hz hlt,
      truncWordCoeff_mul_eq_zero_of_lt hv' hu' z hz (by omega), sub_zero]
  have hrem_mem : u⁻¹ * v⁻¹ ∈ jetFiltration n r 1 := by simp
  have hcomm_eq : ⁅u, v⁆.val - 1 = d + d * ((u⁻¹ * v⁻¹).val - 1) := by
    rw [jetCommutator_val_sub_one, ← JetGroup.val_mul]; dsimp [d]; noncomm_ring
  apply freeAlg_ext; intro w
  have hrhs_mem : (jetLeadingPart n r s (by omega) u).1 * (jetLeadingPart n r t (by omega) v).1 -
      (jetLeadingPart n r t (by omega) v).1 * (jetLeadingPart n r s (by omega) u).1 ∈
      freeAlgHomogeneous n (s + t) :=
    sub_mem
      (mul_mem_freeAlgHomogeneous (jetLeadingPart n r s (by omega) u).2
        (jetLeadingPart n r t (by omega) v).2)
      (Nat.add_comm t s ▸ mul_mem_freeAlgHomogeneous
        (jetLeadingPart n r t (by omega) v).2 (jetLeadingPart n r s (by omega) u).2)
  rw [jetLeadingPart, freeAlgWordCoeff_truncHomogeneousProj]
  split_ifs with hw
  · rw [hcomm_eq, map_add,
      truncWordCoeff_mul_eq_zero_of_lt hd_zero (mem_jetFiltration_iff.mp hrem_mem) w
        (hw ▸ hst) (by omega), add_zero]
    dsimp [d]; rw [map_sub, map_sub, truncWordCoeff_mul, truncWordCoeff_mul, freeAlgWordCoeff_mul,
      freeAlgWordCoeff_mul]
    have hsplit_term : ∀ (a b : TruncFreeAlg n r) (sa tb : ℕ) (hsa : sa ≤ r) (htb : tb ≤ r)
        (hst_eq : sa + tb = s + t)
        (ha : ∀ (z : FreeMonoid (Fin n)) (hz : z.toList.length ≤ r),
          z.toList.length < sa → truncWordCoeff n r z hz a = 0)
        (hb : ∀ (z : FreeMonoid (Fin n)) (hz : z.toList.length ≤ r),
          z.toList.length < tb → truncWordCoeff n r z hz b = 0)
        (k : Fin (w.toList.length + 1)),
        truncWordCoeff n r (FreeMonoid.ofList (w.toList.take k.val))
          (by change (w.toList.take k.val).length ≤ r; rw [List.length_take]; omega) a *
        truncWordCoeff n r (FreeMonoid.ofList (w.toList.drop k.val))
          (by change (w.toList.drop k.val).length ≤ r; rw [List.length_drop]; omega) b =
        freeAlgWordCoeff ℚ n (FreeMonoid.ofList (w.toList.take k.val))
          (truncHomogeneousProj n r sa hsa a).1 *
        freeAlgWordCoeff ℚ n (FreeMonoid.ofList (w.toList.drop k.val))
          (truncHomogeneousProj n r tb htb b).1 := by
      intro a b sa tb hsa htb hst_eq ha hb k
      let w₁ := FreeMonoid.ofList (w.toList.take k.val)
      let w₂ := FreeMonoid.ofList (w.toList.drop k.val)
      have hlen_w : w.toList.length = s + t := hw
      have hk_le : k.val ≤ s + t := by have := k.isLt; omega
      have hl1 : w₁.toList.length = k.val := by
        change (w.toList.take k.val).length = k.val; rw [List.length_take]; omega
      have hl2 : w₂.toList.length = s + t - k.val := by
        change (w.toList.drop k.val).length = s + t - k.val
        rw [List.length_drop]; omega
      rw [freeAlgWordCoeff_truncHomogeneousProj, freeAlgWordCoeff_truncHomogeneousProj]
      rcases lt_trichotomy (k.val : ℕ) sa with hlt | heq | hgt
      · have hlt1 : w₁.toList.length < sa := by omega
        have hne1 : ¬ w₁.toList.length = sa := by omega
        have hif1 : (if hw : w₁.toList.length = sa then
            truncWordCoeff n r w₁ (hw ▸ hsa) a else 0) = 0 :=
          dite_eq_right_iff.mpr fun h ↦ (hne1 h).elim
        rw [ha w₁ (by omega) hlt1, zero_mul, hif1, zero_mul]
      · have heq1 : (w.toList.take k.val).length = sa := by
          change w₁.toList.length = sa; omega
        have heq2 : (w.toList.drop k.val).length = tb := by
          change w₂.toList.length = tb; omega
        simp only [heq1, heq2, ↓reduceDIte]
      · have hlt2 : w₂.toList.length < tb := by omega
        have hne2 : ¬ w₂.toList.length = tb := by omega
        have hif2 : (if hw : w₂.toList.length = tb then
            truncWordCoeff n r w₂ (hw ▸ htb) b else 0) = 0 :=
          dite_eq_right_iff.mpr fun h ↦ (hne2 h).elim
        rw [hb w₂ (by omega) hlt2, mul_zero, hif2, mul_zero]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦
        hsplit_term (u.val - 1) (v.val - 1) s t (by omega) (by omega) rfl hu' hv' k
    · exact Finset.sum_congr rfl fun k _ ↦
        hsplit_term (v.val - 1) (u.val - 1) t s (by omega) (by omega) (Nat.add_comm t s) hv' hu' k
  · exact (freeAlgWordCoeff_eq_zero_of_mem_homogeneous hrhs_mem hw).symm

private noncomputable def freeGroupGradedPieceHom (n m : ℕ) :
    ↥((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries m) →*
      Multiplicative (FreeAlgebra ℚ (Fin n)) where
  toFun g := Multiplicative.ofAdd
    (jetLeadingPart n (m + 1) (m + 1) le_rfl (freeMagnusHom n (m + 1) g.1)).1
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have h1 : freeMagnusHom n (m + 1) g₁.1 ∈ jetFiltration n (m + 1) (m + 1) := by
      simpa using magnusHom_maps_lcs_to_jetFiltration n (m + 1) (m + 1)
        (freeNilpotentMk n (m + 1) g₁.1)
        (by rw [freeNilpotentLCS_def, ← map_freeNilpotentMk_lowerCentralSeries]
            exact Subgroup.mem_map_of_mem _ g₁.2)
    have h2 : freeMagnusHom n (m + 1) g₂.1 ∈ jetFiltration n (m + 1) (m + 1) := by
      simpa using magnusHom_maps_lcs_to_jetFiltration n (m + 1) (m + 1)
        (freeNilpotentMk n (m + 1) g₂.1)
        (by rw [freeNilpotentLCS_def, ← map_freeNilpotentMk_lowerCentralSeries]
            exact Subgroup.mem_map_of_mem _ g₂.2)
    rw [Subgroup.coe_mul, map_mul, jetLeadingPart_mul_of_mem (Nat.succ_pos m) le_rfl h1 h2,
      Submodule.coe_add, ofAdd_add]

private noncomputable def freeGroupGradedPieceToFreeAlg (n m : ℕ) :
    (isStronglyCentralFiltration_lowerCentralSeries
      (G := FreeGroup (Fin n))).GradedPiece m →+ FreeAlgebra ℚ (Fin n) :=
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
  let _ : (((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1)).subgroupOf
      ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries m)).Normal :=
    hF.normal_subgroupOf_succ m
  let qhom : ↥((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries m) ⧸
      ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1)).subgroupOf
        ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries m) →*
      Multiplicative (FreeAlgebra ℚ (Fin n)) :=
    QuotientGroup.lift _ (freeGroupGradedPieceHom n m) fun g hg ↦ by
      change g.1 ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1) at hg
      have hm1 : freeMagnusHom n (m + 1) g.1 ∈ jetFiltration n (m + 1) (m + 2) := by
        simpa using magnusHom_maps_lcs_to_jetFiltration n (m + 1) (m + 2)
          (freeNilpotentMk n (m + 1) g.1)
          (by rw [freeNilpotentLCS_def, show m + 2 - 1 = m + 1 by omega,
                ← map_freeNilpotentMk_lowerCentralSeries]
              exact Subgroup.mem_map_of_mem _ hg)
      have hbot : freeMagnusHom n (m + 1) g.1 = 1 :=
        Subgroup.mem_bot.mp
          ((jetFiltration_eq_bot_of_lt (n := n) (r := m + 1) (s := m + 2) (by omega)) ▸ hm1)
      change Multiplicative.ofAdd
        (jetLeadingPart n (m + 1) (m + 1) le_rfl (freeMagnusHom n (m + 1) g.1)).1 = 1
      rw [hbot, jetLeadingPart_one, Submodule.coe_zero, ofAdd_zero]
  { toFun := fun u ↦ Multiplicative.toAdd (qhom u.toMul)
    map_zero' := by
      have h0 : (0 : hF.GradedPiece m) = hF.gradedSymbol m 1 := (hF.gradedSymbol_one m).symm
      rw [h0, IsStronglyCentralFiltration.gradedSymbol_def]
      change Multiplicative.toAdd (qhom (QuotientGroup.mk 1)) = 0
      rw [QuotientGroup.mk_one, qhom.map_one]; rfl
    map_add' := fun u v ↦ by
      obtain ⟨x, rfl⟩ := hF.gradedSymbol_surjective m u
      obtain ⟨y, rfl⟩ := hF.gradedSymbol_surjective m v
      rw [← hF.gradedSymbol_mul m x y, IsStronglyCentralFiltration.gradedSymbol_def,
        IsStronglyCentralFiltration.gradedSymbol_def,
        IsStronglyCentralFiltration.gradedSymbol_def]
      change Multiplicative.toAdd (qhom (QuotientGroup.mk (x * y))) =
        Multiplicative.toAdd (qhom (QuotientGroup.mk x)) +
          Multiplicative.toAdd (qhom (QuotientGroup.mk y))
      rw [QuotientGroup.mk_mul, qhom.map_mul]; rfl }

private theorem freeGroupGradedPieceToFreeAlg_symbol (n m : ℕ)
    (g : ↥((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries m)) :
    freeGroupGradedPieceToFreeAlg n m
      ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))).gradedSymbol m g) =
      (jetLeadingPart n (m + 1) (m + 1) le_rfl (freeMagnusHom n (m + 1) g.1)).1 := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
  let _ : (((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1)).subgroupOf
      ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries m)).Normal :=
    hF.normal_subgroupOf_succ m
  rw [IsStronglyCentralFiltration.gradedSymbol_def]
  change Multiplicative.toAdd (QuotientGroup.lift _ (freeGroupGradedPieceHom n m) _
    (QuotientGroup.mk g)) = _
  rw [QuotientGroup.lift_mk]; rfl

private theorem jetLeadingPart_freeMagnusHom_indep {n m r : ℕ} (hmr : m + 1 ≤ r)
    (g : FreeGroup (Fin n)) :
    (jetLeadingPart n r (m + 1) hmr (freeMagnusHom n r g)).1 =
      (jetLeadingPart n (m + 1) (m + 1) le_rfl (freeMagnusHom n (m + 1) g)).1 := by
  let π : TruncFreeAlg n r →ₐ[ℚ] TruncFreeAlg n (m + 1) :=
    Ideal.Quotient.liftₐ (freeAlgIdeal n (r + 1)) (truncMk n (m + 1)) fun a ha ↦ by
      apply truncFreeAlg_ext; intro w hw
      rw [truncWordCoeff_mk, map_zero]
      exact (mem_freeAlgIdeal_iff.mp ha) w (by omega)
  have hπ_mk : ∀ a : FreeAlgebra ℚ (Fin n), π (truncMk n r a) = truncMk n (m + 1) a := fun a ↦ by
    rw [truncMk_def n r, Ideal.Quotient.mkₐ_eq_mk]; rfl
  have hπ_coeff : ∀ (w : FreeMonoid (Fin n)) (hw : w.toList.length ≤ m + 1) (x : TruncFreeAlg n r),
      truncWordCoeff n (m + 1) w hw (π x) = truncWordCoeff n r w (hw.trans hmr) x := by
    intro w hw x; obtain ⟨a, rfl⟩ := truncMk_surjective n r x
    rw [hπ_mk, truncWordCoeff_mk, truncWordCoeff_mk]
  have hπ_magnus : π (freeMagnusHom n r g).val = (freeMagnusHom n (m + 1) g).val := by
    let jetUnit (r' : ℕ) : JetGroup n r' →* (TruncFreeAlg n r')ˣ :=
      { toFun := fun u ↦ ⟨u.val, u⁻¹.val, u.mul_inv_val, u.inv_mul_val⟩
        map_one' := Units.ext rfl
        map_mul' := fun u v ↦ Units.ext (JetGroup.val_mul u v) }
    have hψ : (Units.map π.toMonoidHom).comp ((jetUnit r).comp (freeMagnusHom n r)) =
        (jetUnit (m + 1)).comp (freeMagnusHom n (m + 1)) := by
      ext1 i; apply Units.ext; simp [jetUnit, jetGen_val, truncGen_def, hπ_mk]
    exact congrArg Units.val (DFunLike.congr_fun hψ g)
  apply freeAlg_ext; intro w
  rw [jetLeadingPart, jetLeadingPart, freeAlgWordCoeff_truncHomogeneousProj,
    freeAlgWordCoeff_truncHomogeneousProj]
  split_ifs with hw
  · rw [← hπ_magnus, ← map_one π, ← map_sub, hπ_coeff w (by omega)]
  · rfl

private noncomputable def freeGroupGradedToFreeAlgLin (n : ℕ) :
    Group.LowerCentralLieRing (FreeGroup (Fin n)) →ₗ[ℤ] FreeAlgebra ℚ (Fin n) :=
  DirectSum.toModule ℤ ℕ (FreeAlgebra ℚ (Fin n)) fun m ↦
    (freeGroupGradedPieceToFreeAlg n m).toIntLinearMap

private theorem freeGroupGradedToFreeAlgLin_of (n m : ℕ)
    (v : (isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))).GradedPiece m) :
    freeGroupGradedToFreeAlgLin n (Group.lowerCentralLieOf (FreeGroup (Fin n)) m v) =
      freeGroupGradedPieceToFreeAlg n m v := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
  rw [Group.lowerCentralLieOf_def]
  change (DirectSum.toModule ℤ ℕ (FreeAlgebra ℚ (Fin n))
      fun k ↦ (freeGroupGradedPieceToFreeAlg n k).toIntLinearMap) (hF.gradedOf m v) = _
  rw [← hF.gradedLof_apply, hF.gradedLof_def]
  exact DirectSum.toModule_lof ℤ m v

private theorem freeGroupGradedToFreeAlgLin_lie (n : ℕ)
    (x y : Group.LowerCentralLieRing (FreeGroup (Fin n))) :
    freeGroupGradedToFreeAlgLin n ⁅x, y⁆ =
      ⁅freeGroupGradedToFreeAlgLin n x, freeGroupGradedToFreeAlgLin n y⁆ := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
  let F : hF.AssociatedGraded →ₗ[ℤ] FreeAlgebra ℚ (Fin n) :=
    DirectSum.toModule ℤ ℕ (FreeAlgebra ℚ (Fin n)) fun m ↦
      (freeGroupGradedPieceToFreeAlg n m).toIntLinearMap
  have hF_eq (z : hF.AssociatedGraded) : F z = freeGroupGradedToFreeAlgLin n z := rfl
  let x' : hF.AssociatedGraded := x
  let y' : hF.AssociatedGraded := y
  change F ⁅x', y'⁆ = ⁅F x', F y'⁆
  induction x' using IsStronglyCentralFiltration.induction_on with
  | zero => rw [zero_lie, map_zero, zero_lie]
  | add a b ha hb => rw [add_lie, map_add, ha, hb, map_add, add_lie]
  | of m₁ u₁ =>
    induction y' using IsStronglyCentralFiltration.induction_on with
    | zero => rw [lie_zero, map_zero, lie_zero]
    | add a b ha hb => rw [lie_add, map_add, ha, hb, map_add, lie_add]
    | of m₂ u₂ =>
      obtain ⟨g₁, rfl⟩ := hF.gradedSymbol_surjective m₁ u₁
      obtain ⟨g₂, rfl⟩ := hF.gradedSymbol_surjective m₂ u₂
      rw [hF.gradedOf_gradedSymbol_lie]
      have hF_of (m : ℕ) (v : hF.GradedPiece m) :
          F (hF.gradedOf m v) = freeGroupGradedPieceToFreeAlg n m v := by
        change (DirectSum.toModule ℤ ℕ (FreeAlgebra ℚ (Fin n))
            fun k ↦ (freeGroupGradedPieceToFreeAlg n k).toIntLinearMap) (hF.gradedOf m v) = _
        rw [← hF.gradedLof_apply, hF.gradedLof_def]
        exact DirectSum.toModule_lof ℤ m v
      rw [hF_of, hF_of, hF_of, freeGroupGradedPieceToFreeAlg_symbol,
        freeGroupGradedPieceToFreeAlg_symbol, freeGroupGradedPieceToFreeAlg_symbol]
      have h1R := (jetLeadingPart_freeMagnusHom_indep (r := m₁ + m₂ + 2)
        (by omega : m₁ + 1 ≤ m₁ + m₂ + 2) g₁.1).symm
      have h2R := (jetLeadingPart_freeMagnusHom_indep (r := m₁ + m₂ + 2)
        (by omega : m₂ + 1 ≤ m₁ + m₂ + 2) g₂.1).symm
      have h12R : (jetLeadingPart n (m₁ + m₂ + 1 + 1) (m₁ + m₂ + 1 + 1) le_rfl
          (freeMagnusHom n (m₁ + m₂ + 1 + 1) ⁅g₁.1, g₂.1⁆)).1 =
          (jetLeadingPart n (m₁ + m₂ + 2) ((m₁ + 1) + (m₂ + 1)) (by omega)
            ⁅freeMagnusHom n (m₁ + m₂ + 2) g₁.1, freeMagnusHom n (m₁ + m₂ + 2) g₂.1⁆).1 := by
        rw [← map_commutatorElement,
          ← jetLeadingPart_freeMagnusHom_indep (r := m₁ + m₂ + 2) (m := m₁ + m₂ + 1)
            (by omega) ⁅g₁.1, g₂.1⁆]
        apply freeAlg_ext; intro w
        rw [jetLeadingPart, jetLeadingPart, freeAlgWordCoeff_truncHomogeneousProj,
          freeAlgWordCoeff_truncHomogeneousProj]
        split_ifs with h1 h2
        · rfl
        · exact (h2 (by omega)).elim
        · exact (h1 (by omega)).elim
        · rfl
      have hg₁_mem : freeMagnusHom n (m₁ + m₂ + 2) g₁.1 ∈
          jetFiltration n (m₁ + m₂ + 2) (m₁ + 1) := by
        simpa using magnusHom_maps_lcs_to_jetFiltration n (m₁ + m₂ + 2) (m₁ + 1)
          (freeNilpotentMk n (m₁ + m₂ + 2) g₁.1)
          (by rw [freeNilpotentLCS_def, ← map_freeNilpotentMk_lowerCentralSeries]
              exact Subgroup.mem_map_of_mem _ g₁.2)
      have hg₂_mem : freeMagnusHom n (m₁ + m₂ + 2) g₂.1 ∈
          jetFiltration n (m₁ + m₂ + 2) (m₂ + 1) := by
        simpa using magnusHom_maps_lcs_to_jetFiltration n (m₁ + m₂ + 2) (m₂ + 1)
          (freeNilpotentMk n (m₁ + m₂ + 2) g₂.1)
          (by rw [freeNilpotentLCS_def, ← map_freeNilpotentMk_lowerCentralSeries]
              exact Subgroup.mem_map_of_mem _ g₂.2)
      rw [h1R, h2R, h12R,
        jetLeadingPart_commutator (by omega) (by omega) (by omega) hg₁_mem hg₂_mem]
      rfl

private noncomputable def freeGroupGradedToFreeAlgLieHom (n : ℕ) :
    Group.LowerCentralLieRing (FreeGroup (Fin n)) →ₗ⁅ℤ⁆ FreeAlgebra ℚ (Fin n) :=
  { freeGroupGradedToFreeAlgLin n with map_lie' := freeGroupGradedToFreeAlgLin_lie n _ _ }

private noncomputable def freeLieIntToLowerCentral (n : ℕ) :
    FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ Group.LowerCentralLieRing (FreeGroup (Fin n)) :=
  FreeLieAlgebra.lift ℤ fun i ↦
    Group.lowerCentralLieOf (FreeGroup (Fin n)) 0
      ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))).gradedSymbol 0
        ⟨FreeGroup.of i, Subgroup.mem_top _⟩)

private theorem freeLieIntToLowerCentral_of (n : ℕ) (i : Fin n) :
    freeLieIntToLowerCentral n (FreeLieAlgebra.of ℤ i) =
      Group.lowerCentralLieOf (FreeGroup (Fin n)) 0
        ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))).gradedSymbol 0
          ⟨FreeGroup.of i, Subgroup.mem_top _⟩) := by
  rw [freeLieIntToLowerCentral]
  exact FreeLieAlgebra.lift_of_apply (R := ℤ) (X := Fin n)
    (L := Group.LowerCentralLieRing (FreeGroup (Fin n))) _ i

private theorem comp_freeLieIntToLowerCentral_eq_cast (n : ℕ) :
    ∀ x : FreeLieAlgebra ℤ (Fin n),
      freeGroupGradedToFreeAlgLieHom n (freeLieIntToLowerCentral n x) =
        freeLieIntToFreeAlg n x := by
  let ψ : FreeLieAlgebra ℤ (Fin n) →ₗ⁅ℤ⁆ FreeAlgebra ℚ (Fin n) :=
    { toLinearMap := (freeGroupGradedToFreeAlgLieHom n : _ →ₗ[ℤ] FreeAlgebra ℚ (Fin n)).comp
        (freeLieIntToLowerCentral n : _ →ₗ[ℤ] Group.LowerCentralLieRing (FreeGroup (Fin n)))
      map_lie' := fun {x y} ↦ by
        change freeGroupGradedToFreeAlgLieHom n (freeLieIntToLowerCentral n ⁅x, y⁆) =
          ⁅freeGroupGradedToFreeAlgLieHom n (freeLieIntToLowerCentral n x),
            freeGroupGradedToFreeAlgLieHom n (freeLieIntToLowerCentral n y)⁆
        rw [LieHom.map_lie, LieHom.map_lie] }
  have hcomp : ψ = freeLieIntToFreeAlg n := by
    ext i
    let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
    change freeGroupGradedToFreeAlgLieHom n (freeLieIntToLowerCentral n (FreeLieAlgebra.of ℤ i)) =
      freeLieIntToFreeAlg n (FreeLieAlgebra.of ℤ i)
    rw [freeLieIntToLowerCentral_of, freeLieIntToFreeAlg_of]
    change freeGroupGradedToFreeAlgLin n _ = _
    rw [freeGroupGradedToFreeAlgLin_of, freeGroupGradedPieceToFreeAlg_symbol, freeMagnusHom_of,
      jetLeadingPart, jetGen_val, add_sub_cancel_left, truncGen_def,
      truncHomogeneousProj_mk_of_mem n 1 1 le_rfl
        (by simpa [← freeAlgWord_of] using
          word_mem_freeAlgHomogeneous (n := n) (s := 1) (w := FreeMonoid.of i) rfl)]
  exact fun x ↦ DFunLike.congr_fun hcomp x

private theorem freeLieInt_degree0_surjective (n : ℕ) (w : FreeGroup (Fin n)) :
    ∃ x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ (Fin n) 1,
      freeLieIntToLowerCentral n x =
        Group.lowerCentralLieOf (FreeGroup (Fin n)) 0
          ((isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))).gradedSymbol 0
            ⟨w, by simp⟩) := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
  let S : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {w | ∃ x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ (Fin n) 1,
        freeLieIntToLowerCentral n x = Group.lowerCentralLieOf (FreeGroup (Fin n)) 0
          (hF.gradedSymbol 0 ⟨w, by simp⟩)}
      one_mem' := ⟨0, Submodule.zero_mem _, by
        rw [map_zero]
        change 0 = Group.lowerCentralLieOf (FreeGroup (Fin n)) 0 (hF.gradedSymbol 0 1)
        rw [hF.gradedSymbol_one, map_zero]⟩
      mul_mem' := fun {a b} ⟨xa, hxa, hea⟩ ⟨xb, hxb, heb⟩ ↦
        ⟨xa + xb, add_mem hxa hxb, by
          rw [map_add, hea, heb, ← map_add]
          congr 1; exact (hF.gradedSymbol_mul 0 ⟨a, by simp⟩ ⟨b, by simp⟩).symm⟩
      inv_mem' := fun {a} ⟨xa, hxa, hea⟩ ↦
        ⟨-xa, neg_mem hxa, by
          rw [map_neg, hea, ← map_neg]
          congr 1; exact (hF.gradedSymbol_inv 0 ⟨a, by simp⟩).symm⟩ }
  have htop : S = ⊤ := eq_top_iff.mpr <| by
    rw [← FreeGroup.closure_range_of (Fin n), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeLieAlgebra.of ℤ i, by
      simpa [← TauCeti.FreeLieAlgebra.word_of] using
        TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule ℤ (FreeMagma.of i),
      freeLieIntToLowerCentral_of n i⟩
  exact (eq_top_iff.mp htop) (Subgroup.mem_top w)

private theorem freeLieInt_surjective_onto_gradedPiece (n : ℕ) :
    ∀ (m : ℕ) (u : (isStronglyCentralFiltration_lowerCentralSeries
        (G := FreeGroup (Fin n))).GradedPiece m),
      ∃ x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ (Fin n) (m + 1),
        freeLieIntToLowerCentral n x = Group.lowerCentralLieOf (FreeGroup (Fin n)) m u := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
  intro m
  induction m with
  | zero =>
    intro u; obtain ⟨g, rfl⟩ := hF.gradedSymbol_surjective 0 u
    exact freeLieInt_degree0_surjective n g.1
  | succ m ih =>
    intro u; obtain ⟨g, rfl⟩ := hF.gradedSymbol_surjective (m + 1) u
    have hg : g.1 ∈ ⁅(⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries m, ⊤⁆ := g.2
    let P : FreeGroup (Fin n) → Prop := fun w ↦
      ∀ hw : w ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1),
        ∃ x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule ℤ (Fin n) (m + 1 + 1),
          freeLieIntToLowerCentral n x =
            Group.lowerCentralLieOf (FreeGroup (Fin n)) (m + 1) (hF.gradedSymbol (m + 1) ⟨w, hw⟩)
    suffices hP : P g.1 from hP g.2
    refine Subgroup.closure_induction (fun z hz _ ↦ ?_)
      (fun _ ↦ ⟨0, Submodule.zero_mem _, by
        rw [map_zero]
        change 0 = Group.lowerCentralLieOf (FreeGroup (Fin n)) (m + 1) (hF.gradedSymbol (m + 1) 1)
        rw [hF.gradedSymbol_one, map_zero]⟩)
      (fun a b ha_cl hb_cl iha ihb _ ↦ by
        have ha : a ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1) := ha_cl
        have hb : b ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1) := hb_cl
        obtain ⟨xa, hxa, hea⟩ := iha ha; obtain ⟨xb, hxb, heb⟩ := ihb hb
        exact ⟨xa + xb, add_mem hxa hxb, by
          rw [map_add, hea, heb, ← map_add]
          congr 1; exact (hF.gradedSymbol_mul (m + 1) ⟨a, ha⟩ ⟨b, hb⟩).symm⟩)
      (fun a ha_cl iha _ ↦ by
        have ha : a ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (m + 1) := ha_cl
        obtain ⟨xa, hxa, hea⟩ := iha ha
        exact ⟨-xa, neg_mem hxa, by
          rw [map_neg, hea, ← map_neg]
          congr 1; exact (hF.gradedSymbol_inv (m + 1) ⟨a, ha⟩).symm⟩) hg
    rcases hz with ⟨a, ha, b, _, rfl⟩
    obtain ⟨xa, hxa, hea⟩ := ih (hF.gradedSymbol m ⟨a, ha⟩)
    obtain ⟨xb, hxb, heb⟩ := freeLieInt_degree0_surjective n b
    refine ⟨⁅xa, xb⁆, SetLike.GradedBracket.bracket_mem hxa hxb, ?_⟩
    rw [LieHom.map_lie, hea, heb, Group.lowerCentralLieOf_lie]

private theorem freeGroupGradedPieceToFreeAlg_injective (n m : ℕ) :
    Function.Injective (freeGroupGradedPieceToFreeAlg n m) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu0 ↦ ?_
  obtain ⟨x, hx_hom, hx_eq⟩ := freeLieInt_surjective_onto_gradedPiece n m u
  have hcast0 : freeLieIntToFreeAlg n x = 0 := by
    rw [← comp_freeLieIntToLowerCentral_eq_cast, hx_eq]
    change freeGroupGradedToFreeAlgLin n (Group.lowerCentralLieOf (FreeGroup (Fin n)) m u) = 0
    rw [freeGroupGradedToFreeAlgLin_of]; exact hu0
  have hx0 : x = 0 := freeLieIntToFreeAlg_eq_zero_of_homogeneous hx_hom hcast0
  rw [hx0, map_zero, ← map_zero (Group.lowerCentralLieOf (FreeGroup (Fin n)) m)] at hx_eq
  exact Group.lowerCentralLieOf_injective (FreeGroup (Fin n)) m hx_eq.symm

private theorem freeMagnus_mem_lcs_of_mem_jetFiltration (n r : ℕ) :
    ∀ s : ℕ, 1 ≤ s → s ≤ r + 1 →
      ∀ g : FreeGroup (Fin n), freeMagnusHom n r g ∈ jetFiltration n r s →
        g ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (s - 1) := by
  let hF := isStronglyCentralFiltration_lowerCentralSeries (G := FreeGroup (Fin n))
  intro s hs1 hsr
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; intro g _; simp
    · intro g hg
      have hk1 : 1 ≤ k := by omega
      have hg_prev : g ∈ (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries (k - 1) :=
        ih hk1 (by omega) g (jetFiltration_antitone n r (Nat.le_succ k) hg)
      have hlead_r : jetLeadingPart n r k (by omega) (freeMagnusHom n r g) = 0 :=
        (jetLeadingPart_eq_zero_iff_mem_succ (by omega)
          (jetFiltration_antitone n r (Nat.le_succ k) hg)).mpr hg
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      subst hk'
      have hlead_k : (jetLeadingPart n (k' + 1) (k' + 1) le_rfl
          (freeMagnusHom n (k' + 1) g)).1 = 0 := by
        rw [← jetLeadingPart_freeMagnusHom_indep (r := r) (by omega) g, hlead_r, Submodule.coe_zero]
      have hsym_zero : freeGroupGradedPieceToFreeAlg n k'
          (hF.gradedSymbol k' ⟨g, hg_prev⟩) = 0 := by
        rw [freeGroupGradedPieceToFreeAlg_symbol]; exact hlead_k
      have hu0 : hF.gradedSymbol k' ⟨g, hg_prev⟩ = 0 :=
        freeGroupGradedPieceToFreeAlg_injective n k' (hsym_zero.trans (map_zero _).symm)
      exact (hF.gradedSymbol_eq_zero_iff k' ⟨g, hg_prev⟩).mp hu0

/-- **Magnus's Lower Central Theorem for the Free Nilpotent Group** (Magnus; Serre, *Lie Algebras
and Lie Groups*, Part I, Ch. IV): for every $s \in \mathbb{N}$ and $h \in \mathscr{N}$,
$\rho(h) \in \mathscr{U}^{(s)} \iff h \in \mathscr{N}^{(s)}$. -/
theorem magnus_preimage_jetFiltration (n r s : ℕ) (h : FreeNilpotentGroup n r) :
    magnusHom n r h ∈ jetFiltration n r s ↔ h ∈ freeNilpotentLCS n r s := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ magnusHom_maps_lcs_to_jetFiltration n r s h hh⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · by_cases hsr : s ≤ r + 1
    · obtain ⟨g, rfl⟩ := freeNilpotentMk_surjective n r h
      have hg_mem := freeMagnus_mem_lcs_of_mem_jetFiltration n r s (by omega) hsr g hh
      rw [freeNilpotentLCS_def, ← map_freeNilpotentMk_lowerCentralSeries]
      exact Subgroup.mem_map_of_mem _ hg_mem
    · have hh1 : magnusHom n r h = 1 := Subgroup.mem_bot.mp
        ((jetFiltration_eq_bot_of_lt (n := n) (r := r) (s := s) (by omega)) ▸ hh)
      obtain ⟨g, rfl⟩ := freeNilpotentMk_surjective n r h
      have hg_mem := freeMagnus_mem_lcs_of_mem_jetFiltration n r (r + 1) (by omega) le_rfl g
        (by rw [← magnusHom_mk, hh1]; exact one_mem _)
      have hmk1 : freeNilpotentMk n r g = 1 := (QuotientGroup.eq_one_iff g).mpr hg_mem
      rw [hmk1]; exact one_mem _

/-- **Injectivity of the Magnus homomorphism** $\rho : \mathscr{N} \hookrightarrow \mathscr{U}$. -/
theorem magnusHom_injective (n r : ℕ) : Function.Injective (magnusHom n r) := by
  refine (injective_iff_map_eq_one _).mpr fun h hh1 ↦ ?_
  have hmem : h ∈ freeNilpotentLCS n r (r + 1) :=
    (magnus_preimage_jetFiltration n r (r + 1) h).mp (by rw [hh1]; exact one_mem _)
  rw [freeNilpotentLCS_eq_bot_of_gt n r (Nat.lt_succ_self r)] at hmem
  exact Subgroup.mem_bot.mp hmem

/-- The $s$-th lower central factor group $\mathscr{N}^{(s)} / \mathscr{N}^{(s+1)}$ ($s \ge 1$). -/
abbrev FreeNilpotentFactor (n r s : ℕ) : Type :=
  ↥(freeNilpotentLCS n r s) ⧸ (freeNilpotentLCS n r (s + 1)).subgroupOf (freeNilpotentLCS n r s)

/-- Explicit `CommGroup` structure on `FreeNilpotentFactor n r s` for $s \ge 1$. -/
noncomputable instance instCommGroupFreeNilpotentFactor (n r s : ℕ) [Fact (1 ≤ s)] :
    CommGroup (FreeNilpotentFactor n r s) :=
  { QuotientGroup.Quotient.group _ with
    mul_comm := fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq_iff_div_mem,
        div_eq_mul_inv, mul_inv_rev, ← mul_assoc, ← commutatorElement_def, Subgroup.mem_subgroupOf,
        freeNilpotentLCS_succ_of_pos n r Fact.out]
      exact Subgroup.commutator_mem_commutator y.2 (Subgroup.mem_top _) }

/-- The graded Magnus homomorphism $\sigma^{(s)} : \mathscr{N}^{(s)}/\mathscr{N}^{(s+1)} \to
\mathrm{Multiplicative}(\boldsymbol{A}_s)$ characterized by
$\rho(h) \equiv 1 + \sigma^{(s)}(\bar{h}) \pmod{\boldsymbol{A}^{(s+1)}}$ ($1 \le s \le r$). -/
noncomputable def magnusGradedHom (n r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    FreeNilpotentFactor n r s →* Multiplicative (freeAlgHomogeneous n s) :=
  QuotientGroup.lift _
    { toFun := fun h ↦ Multiplicative.ofAdd (jetLeadingPart n r s hsr (magnusHom n r h.1))
      map_one' := by simp
      map_mul' := fun h₁ h₂ ↦ by
        rw [Subgroup.coe_mul, map_mul,
          jetLeadingPart_mul_of_mem hs1 hsr
            (magnusHom_maps_lcs_to_jetFiltration n r s h₁.1 h₁.2)
            (magnusHom_maps_lcs_to_jetFiltration n r s h₂.1 h₂.2),
          ofAdd_add] }
    fun h hh ↦ by
      rw [Subgroup.mem_subgroupOf] at hh
      change Multiplicative.ofAdd (jetLeadingPart n r s hsr (magnusHom n r h.1)) = 1
      rw [(jetLeadingPart_eq_zero_iff_mem_succ hsr
            (magnusHom_maps_lcs_to_jetFiltration n r s h.1 h.2)).mpr
          (magnusHom_maps_lcs_to_jetFiltration n r (s + 1) h.1 hh),
        ofAdd_zero]

@[simp] theorem toAdd_magnusGradedHom_mk (n r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (h : ↥(freeNilpotentLCS n r s)) :
    Multiplicative.toAdd (magnusGradedHom n r s hs1 hsr (QuotientGroup.mk h)) =
      jetLeadingPart n r s hsr (magnusHom n r h.1) := rfl

/-- Injectivity of the graded Magnus homomorphism $\sigma^{(s)}$. -/
theorem magnusGradedHom_injective (n r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    Function.Injective (magnusGradedHom n r s hs1 hsr) := by
  refine (injective_iff_map_eq_one _).mpr fun q hq1 ↦ ?_
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  have hlead0 : jetLeadingPart n r s hsr (magnusHom n r h.1) = 0 := by
    simpa using congrArg Multiplicative.toAdd hq1
  have hmem_jet : magnusHom n r h.1 ∈ jetFiltration n r (s + 1) :=
    (jetLeadingPart_eq_zero_iff_mem_succ hsr
      (magnusHom_maps_lcs_to_jetFiltration n r s h.1 h.2)).mp hlead0
  exact (QuotientGroup.eq_one_iff h).mpr
    ((magnus_preimage_jetFiltration n r (s + 1) h.1).mp hmem_jet)

/-- Every lower central factor $\mathscr{N}^{(s)} / \mathscr{N}^{(s+1)}$ ($s \ge 1$) is
torsion-free. -/
theorem isMulTorsionFree_freeNilpotentFactor (n r s : ℕ) (hs1 : 1 ≤ s) :
    IsMulTorsionFree (FreeNilpotentFactor n r s) := by
  refine ⟨fun k hk0 q₁ q₂ _ hkq ↦ ?_⟩
  suffices htf : ∀ q : FreeNilpotentFactor n r s, q ^ k = 1 → q = 1 by
    have : Fact (1 ≤ s) := ⟨hs1⟩
    exact mul_inv_eq_one.mp (htf (q₁ * q₂⁻¹) (by rw [mul_pow, inv_pow, hkq, mul_inv_cancel]))
  intro q hqk
  by_cases hsr : s ≤ r
  · apply magnusGradedHom_injective n r s hs1 hsr
    have hmap := congrArg (Multiplicative.toAdd ∘ magnusGradedHom n r s hs1 hsr) hqk
    simp only [Function.comp_apply, map_pow, map_one, toAdd_pow, toAdd_one] at hmap
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have h0 : Multiplicative.toAdd (magnusGradedHom n r s hs1 hsr q) = 0 := by
      have hsmul : (k : ℚ) • Multiplicative.toAdd (magnusGradedHom n r s hs1 hsr q) = 0 := by
        rwa [← Nat.cast_smul_eq_nsmul ℚ] at hmap
      exact (smul_eq_zero.mp hsmul).resolve_left hk_ne
    rw [map_one]; exact Multiplicative.toAdd.injective h0
  · have hbot : freeNilpotentLCS n r s = ⊥ := freeNilpotentLCS_eq_bot_of_gt n r (by omega)
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have hx1 : x = 1 := Subgroup.mem_bot.mp (hbot ▸ hx)
    subst hx1; rfl

/-- **Torsion-freeness of the free nilpotent group $\mathscr{N}$**. -/
theorem isMulTorsionFree_freeNilpotentGroup (n r : ℕ) :
    IsMulTorsionFree (FreeNilpotentGroup n r) := by
  refine ⟨fun k hk0 h₁ h₂ _ hhk ↦ ?_⟩
  have hall : ∀ s : ℕ, 1 ≤ s → s ≤ r + 1 → h₁ * h₂⁻¹ ∈ freeNilpotentLCS n r s := by
    intro s hs1 hsr
    induction s with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hc_mem : h₁ * h₂⁻¹ ∈ freeNilpotentLCS n r m := ih hm1 (by omega)
        let c := h₁ * h₂⁻¹
        have hc_eq : h₁ = c * h₂ := by simp [c]
        have hcomm_mem : ∀ x y : FreeNilpotentGroup n r,
            x ∈ freeNilpotentLCS n r m → ⁅x, y⁆ ∈ freeNilpotentLCS n r (m + 1) := by
          intro x y hx
          rw [freeNilpotentLCS_succ_of_pos n r hm1]
          exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
        let N := freeNilpotentLCS n r (m + 1)
        let q : FreeNilpotentGroup n r →* FreeNilpotentGroup n r ⧸ N := QuotientGroup.mk' N
        have hqc_center : q c ∈ Subgroup.center (FreeNilpotentGroup n r ⧸ N) := by
          rw [Subgroup.mem_center_iff]
          intro ybar
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N ybar
          rw [← map_mul, ← map_mul]
          apply QuotientGroup.eq.mpr
          have hmem2 : (y * c)⁻¹ * (c * y) = ⁅c⁻¹, y⁻¹⁆ := by group
          rw [hmem2]
          exact hcomm_mem c⁻¹ y⁻¹ (inv_mem hc_mem)
        have hpow_mod : q (c ^ k) = 1 := by
          have hcomm_q : Commute (q c) (q h₂) :=
            (Subgroup.mem_center_iff.mp hqc_center (q h₂)).symm
          have h1 : q (h₁ ^ k) = q (c ^ k) * q (h₂ ^ k) := by
            rw [hc_eq, map_pow, map_mul, hcomm_q.mul_pow, ← map_pow, ← map_pow]
          rw [hhk] at h1
          exact mul_right_cancel (b := q (h₂ ^ k)) (by simpa using h1.symm)
        have hck_mem : c ^ k ∈ N := (QuotientGroup.eq_one_iff (c ^ k)).mp
          (by simpa [q] using hpow_mod)
        let fc : FreeNilpotentFactor n r m := QuotientGroup.mk ⟨c, hc_mem⟩
        have hfck : fc ^ k = 1 := by
          rw [← QuotientGroup.mk_pow]
          exact (QuotientGroup.eq_one_iff _).mpr hck_mem
        have hfc1 : fc = 1 :=
          (isMulTorsionFree_freeNilpotentFactor n r m hm1).eq_of_pow_eq_pow_of_commute hk0
            (Commute.one_right fc) (by simpa using hfck)
        exact (QuotientGroup.eq_one_iff (⟨c, hc_mem⟩ : ↥(freeNilpotentLCS n r m))).mp hfc1
  have hr1 := hall (r + 1) (by omega) le_rfl
  rw [freeNilpotentLCS_eq_bot_of_gt n r (Nat.lt_succ_self r)] at hr1
  exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp hr1)

/-- Scoped `IsMulTorsionFree` instance on `FreeNilpotentGroup n r`. -/
scoped instance instIsMulTorsionFreeFreeNilpotentGroup (n r : ℕ) :
    IsMulTorsionFree (FreeNilpotentGroup n r) :=
  isMulTorsionFree_freeNilpotentGroup n r

end MagnusTheoremAndTorsionFree

end Papers.arxiv_2406_02526
