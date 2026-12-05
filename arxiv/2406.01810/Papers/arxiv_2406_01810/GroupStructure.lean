module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v1), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.GroupTheory.PGroup.MaximalClass
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Exponent

import PaperLib.GroupTheory.PGroup.NormalAbelian
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.PGroup

/-!
# Group-Theoretic Construction and Structure Invariants for MIP $2$-Group Counterexamples

We formalize the ambient product construction and Lemma 1 (`\label{lem:group-structure}`) of
Bagiński and Zabielski's alternative perspective on the García-Lucas–del Río–Margolis
counterexamples to the Modular Isomorphism Problem for $p = 2$. For parameters
$k, m, n \in \mathbb{N}$ with $3 \le k \le m < n$, inside the ambient $2$-group
$$P = K \times C \times D, \quad K = D_{2^{k+1}},\quad C = C_{2^n},\quad D = C_{2^m},$$
we construct the two-generator subgroups $G = \langle tc, sd \rangle$ and
$H = \langle tc, tsd \rangle$ together with the index-$2$ abelian subgroup
$M = \langle ts, c, d \rangle$, establish all seven structural invariants (orders, derived
subgroups, lower central series, nilpotency classes, Frattini subgroups, maximal abelian subgroups,
exponents), and prove non-isomorphism $G \not\cong H$ in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2406.01810».AmbientGroup`, `Papers.«arxiv-2406.01810».groupG`,
  `Papers.«arxiv-2406.01810».groupH`, `Papers.«arxiv-2406.01810».subgroupM`: the ambient product
  $P = K \times C \times D$, the generators `xElem`, `yElem`, `zElem`, and the subgroups $G$, $H$,
  and $M$.
* `Papers.«arxiv-2406.01810».natCard_groupG`, `Papers.«arxiv-2406.01810».natCard_groupH`,
  `Papers.«arxiv-2406.01810».map_subtype_commutator_groupG`,
  `Papers.«arxiv-2406.01810».map_subtype_commutator_groupH`,
  `Papers.«arxiv-2406.01810».lowerCentralSeries_ambientGroup`,
  `Papers.«arxiv-2406.01810».map_subtype_lowerCentralSeries_groupG`,
  `Papers.«arxiv-2406.01810».map_subtype_lowerCentralSeries_groupH`,
  `Papers.«arxiv-2406.01810».nilpotencyClass_groupG`,
  `Papers.«arxiv-2406.01810».nilpotencyClass_groupH`,
  `Papers.«arxiv-2406.01810».map_subtype_frattini_groupG`,
  `Papers.«arxiv-2406.01810».map_subtype_frattini_groupH`,
  `Papers.«arxiv-2406.01810».frattini_ambientGroup`,
  `Papers.«arxiv-2406.01810».isMulCommutative_subgroupM`,
  `Papers.«arxiv-2406.01810».isCoatom_subgroupM`,
  `Papers.«arxiv-2406.01810».groupG_inf_subgroupM`,
  `Papers.«arxiv-2406.01810».groupH_inf_subgroupM`,
  `Papers.«arxiv-2406.01810».exponent_subgroupM_subgroupOf_groupG`,
  `Papers.«arxiv-2406.01810».exponent_subgroupM_subgroupOf_groupH`,
  `Papers.«arxiv-2406.01810».isEmpty_mulEquiv_groupG_groupH`: structural invariants and
  non-isomorphism of $G$ and $H$.

## Source correspondence

* `main.tex` (`arXiv:2406.01810v1`):
  * Lines 157–177: `K`, `tK`, `sK`, `rK`, `C`, `D`, `AmbientGroup`, `xElem`, `yElem`, `zElem`,
    `groupG`, `groupH`.
  * `\label{lem:group-structure}` (parts (i)–(vii)): `natCard_groupG`, `natCard_groupH`,
    `map_subtype_commutator_groupG`, `map_subtype_commutator_groupH`, `commutator_ambientGroup`,
    `map_subtype_lowerCentralSeries_groupG`, `map_subtype_lowerCentralSeries_groupH`,
    `nilpotencyClass_groupG`, `nilpotencyClass_groupH`, `nilpotencyClass_ambientGroup`,
    `map_subtype_frattini_groupG`, `map_subtype_frattini_groupH`, `frattini_ambientGroup`,
    `subgroupM`, `isMulCommutative_subgroupM`, `isCoatom_subgroupM`, `groupG_inf_subgroupM`,
    `isCoatom_subgroupM_subgroupOf_groupG`, `groupH_inf_subgroupM`,
    `isCoatom_subgroupM_subgroupOf_groupH`, `exponent_subgroupM_subgroupOf_groupG`,
    `exponent_subgroupM_subgroupOf_groupH`, `isEmpty_mulEquiv_groupG_groupH`.

## Formalization notes

* Proof of `\label{lem:group-structure}` (iii) (`arXiv:2406.01810v1`, line 212): prints
  $z^2 = (tsc)^2 = (ts)^2 c^2$ in place of $z^2 = (tsd)^2 = (ts)^2 d^2$; the statement of (iii)
  remains valid because $z^2 = (ts)^2 d^2$ together with $(ts)^2 \in H'$ still places $d^2$ in
  $\Phi(H)$.
-/

public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_01810

/-! ### 1. Ambient Product $P = K \times C \times D$, Generators, and Subgroups $G, H, M$ -/

section Definitions

/-- Dihedral $2$-group $K = D_{2^{k+1}}$ of order $2^{k+1}$ (`DihedralGroup (2 ^ k)`). -/
abbrev K (k : ℕ) : Type := DihedralGroup (2 ^ k)

/-- First reflection generator $t = \mathrm{sr}\, 0 \in K$. -/
@[expose] def tK (k : ℕ) : K k := DihedralGroup.sr 0

/-- Second reflection generator $s = \mathrm{sr}\, 1 \in K$. -/
@[expose] def sK (k : ℕ) : K k := DihedralGroup.sr 1

/-- Rotation generator $r = \mathrm{r}\, 1 \in K$ satisfying $t s = r$. -/
@[expose] def rK (k : ℕ) : K k := DihedralGroup.r 1

/-- Cyclic $2$-group $C = C_{2^n}$ written multiplicatively. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod (2 ^ n))

/-- Canonical generator $c$ of $C_{2^n}$. -/
@[expose] def cGen (n : ℕ) : C n := Multiplicative.ofAdd 1

/-- Cyclic $2$-group $D = C_{2^m}$ written multiplicatively. -/
abbrev D (m : ℕ) : Type := Multiplicative (ZMod (2 ^ m))

/-- Canonical generator $d$ of $C_{2^m}$. -/
@[expose] def dGen (m : ℕ) : D m := Multiplicative.ofAdd 1

/-- Ambient product $2$-group $P = K \times C \times D$ of order $2^{n+m+k+1}$. -/
abbrev AmbientGroup (k m n : ℕ) : Type := K k × C n × D m

/-- Embedded generator $t = (t_K, 1, 1) \in P$. -/
@[expose] def tElem (k m n : ℕ) : AmbientGroup k m n := (tK k, 1, 1)

/-- Embedded generator $s = (s_K, 1, 1) \in P$. -/
@[expose] def sElem (k m n : ℕ) : AmbientGroup k m n := (sK k, 1, 1)

/-- Embedded rotation generator $r = (r_K, 1, 1) \in P$. -/
@[expose] def rElem (k m n : ℕ) : AmbientGroup k m n := (rK k, 1, 1)

/-- Embedded central generator $c = (1, c_{\mathrm{gen}}, 1) \in P$. -/
@[expose] def cElem (k m n : ℕ) : AmbientGroup k m n := (1, cGen n, 1)

/-- Embedded central generator $d = (1, 1, d_{\mathrm{gen}}) \in P$. -/
@[expose] def dElem (k m n : ℕ) : AmbientGroup k m n := (1, 1, dGen m)

/-- First generator $x = t c$ of both $G$ and $H$. -/
@[expose] def xElem (k m n : ℕ) : AmbientGroup k m n := tElem k m n * cElem k m n

/-- Second generator $y = s d$ of $G$. -/
@[expose] def yElem (k m n : ℕ) : AmbientGroup k m n := sElem k m n * dElem k m n

/-- Second generator $z = t s d = r d$ of $H$. -/
@[expose] def zElem (k m n : ℕ) : AmbientGroup k m n :=
  tElem k m n * sElem k m n * dElem k m n

/-- The subgroup $G = \langle x, y \rangle \le P$. -/
@[expose] def groupG (k m n : ℕ) : Subgroup (AmbientGroup k m n) :=
  Subgroup.closure {xElem k m n, yElem k m n}

/-- The subgroup $H = \langle x, z \rangle \le P$. -/
@[expose] def groupH (k m n : ℕ) : Subgroup (AmbientGroup k m n) :=
  Subgroup.closure {xElem k m n, zElem k m n}

/-- The index-$2$ abelian subgroup $M = \langle t s, c, d \rangle \le P$. -/
@[expose] def subgroupM (k m n : ℕ) : Subgroup (AmbientGroup k m n) :=
  Subgroup.closure {tElem k m n * sElem k m n, cElem k m n, dElem k m n}

/-- Unfolding equation for `tK`. -/
theorem tK_def (k : ℕ) : tK k = DihedralGroup.sr 0 := rfl

/-- Unfolding equation for `sK`. -/
theorem sK_def (k : ℕ) : sK k = DihedralGroup.sr 1 := rfl

/-- Unfolding equation for `rK`. -/
theorem rK_def (k : ℕ) : rK k = DihedralGroup.r 1 := rfl

/-- Unfolding equation for `cGen`. -/
theorem cGen_def (n : ℕ) : cGen n = Multiplicative.ofAdd (1 : ZMod (2 ^ n)) := rfl

/-- Unfolding equation for `dGen`. -/
theorem dGen_def (m : ℕ) : dGen m = Multiplicative.ofAdd (1 : ZMod (2 ^ m)) := rfl

/-- Unfolding equation for `groupG`. -/
theorem groupG_def (k m n : ℕ) :
    groupG k m n = Subgroup.closure {xElem k m n, yElem k m n} := rfl

/-- Unfolding equation for `groupH`. -/
theorem groupH_def (k m n : ℕ) :
    groupH k m n = Subgroup.closure {xElem k m n, zElem k m n} := rfl

/-- Unfolding equation for `subgroupM`. -/
theorem subgroupM_def (k m n : ℕ) :
    subgroupM k m n = Subgroup.closure {tElem k m n * sElem k m n, cElem k m n, dElem k m n} :=
  rfl

/-- Product of the dihedral reflection generators: $t_K s_K = r_K$. -/
@[simp] theorem tK_mul_sK (k : ℕ) : tK k * sK k = rK k := by simp [tK, sK, rK]

/-- Square of `tK` is `1`. -/
@[simp] theorem tK_sq (k : ℕ) : tK k ^ 2 = 1 := by simp [sq, tK]

/-- Square of `sK` is `1`. -/
@[simp] theorem sK_sq (k : ℕ) : sK k ^ 2 = 1 := by simp [sq, sK]

/-- Conjugating $r_K$ by $t_K$ inverts $r_K$: $t_K^{-1} r_K t_K = r_K^{-1}$. -/
@[simp] theorem inv_tK_mul_rK_mul_tK (k : ℕ) : (tK k)⁻¹ * rK k * tK k = (rK k)⁻¹ := by
  simp [tK, rK]

/-- Conjugating $r_K$ by $s_K$ inverts $r_K$: $s_K^{-1} r_K s_K = r_K^{-1}$. -/
@[simp] theorem inv_sK_mul_rK_mul_sK (k : ℕ) : (sK k)⁻¹ * rK k * sK k = (rK k)⁻¹ := by
  simp [sK, rK]

/-- Product of embedded reflections: $t s = r$. -/
theorem tElem_mul_sElem (k m n : ℕ) : tElem k m n * sElem k m n = rElem k m n := by
  refine Prod.ext (tK_mul_sK k) (Prod.ext (mul_one _) (mul_one _))

/-- Component representation of `tElem`. -/
@[simp] theorem tElem_eq (k m n : ℕ) : tElem k m n = (tK k, 1, 1) := rfl

/-- Component representation of `sElem`. -/
@[simp] theorem sElem_eq (k m n : ℕ) : sElem k m n = (sK k, 1, 1) := rfl

/-- Component representation of `rElem`. -/
@[simp] theorem rElem_eq (k m n : ℕ) : rElem k m n = (rK k, 1, 1) := rfl

/-- Component representation of `cElem`. -/
@[simp] theorem cElem_eq (k m n : ℕ) : cElem k m n = (1, cGen n, 1) := rfl

/-- Component representation of `dElem`. -/
@[simp] theorem dElem_eq (k m n : ℕ) : dElem k m n = (1, 1, dGen m) := rfl

/-- Component representation of `xElem`. -/
@[simp] theorem xElem_eq (k m n : ℕ) : xElem k m n = (tK k, cGen n, 1) := by
  simp [xElem]

/-- Component representation of `yElem`. -/
@[simp] theorem yElem_eq (k m n : ℕ) : yElem k m n = (sK k, 1, dGen m) := by
  simp [yElem]

/-- Component representation of `zElem`. -/
@[simp] theorem zElem_eq (k m n : ℕ) : zElem k m n = (rK k, 1, dGen m) := by
  simp [zElem]

/-- `xElem` lies in `groupG`. -/
theorem xElem_mem_groupG (k m n : ℕ) : xElem k m n ∈ groupG k m n :=
  Subgroup.subset_closure (by simp)

/-- `yElem` lies in `groupG`. -/
theorem yElem_mem_groupG (k m n : ℕ) : yElem k m n ∈ groupG k m n :=
  Subgroup.subset_closure (by simp)

/-- `xElem` lies in `groupH`. -/
theorem xElem_mem_groupH (k m n : ℕ) : xElem k m n ∈ groupH k m n :=
  Subgroup.subset_closure (by simp)

/-- `zElem` lies in `groupH`. -/
theorem zElem_mem_groupH (k m n : ℕ) : zElem k m n ∈ groupH k m n :=
  Subgroup.subset_closure (by simp)

/-- Generator $x$ viewed as an element of $G$. -/
@[expose] def xG (k m n : ℕ) : ↥(groupG k m n) := ⟨xElem k m n, xElem_mem_groupG k m n⟩

/-- Generator $y$ viewed as an element of $G$. -/
@[expose] def yG (k m n : ℕ) : ↥(groupG k m n) := ⟨yElem k m n, yElem_mem_groupG k m n⟩

/-- Generator $x$ viewed as an element of $H$. -/
@[expose] def xH (k m n : ℕ) : ↥(groupH k m n) := ⟨xElem k m n, xElem_mem_groupH k m n⟩

/-- Generator $z$ viewed as an element of $H$. -/
@[expose] def zH (k m n : ℕ) : ↥(groupH k m n) := ⟨zElem k m n, zElem_mem_groupH k m n⟩

/-- Coercion of `xG` to `AmbientGroup`. -/
@[simp] theorem coe_xG (k m n : ℕ) : (xG k m n : AmbientGroup k m n) = xElem k m n := rfl

/-- Coercion of `yG` to `AmbientGroup`. -/
@[simp] theorem coe_yG (k m n : ℕ) : (yG k m n : AmbientGroup k m n) = yElem k m n := rfl

/-- Coercion of `xH` to `AmbientGroup`. -/
@[simp] theorem coe_xH (k m n : ℕ) : (xH k m n : AmbientGroup k m n) = xElem k m n := rfl

/-- Coercion of `zH` to `AmbientGroup`. -/
@[simp] theorem coe_zH (k m n : ℕ) : (zH k m n : AmbientGroup k m n) = zElem k m n := rfl

/-- `groupG` is generated by `xG` and `yG` internally. -/
theorem closure_xG_yG (k m n : ℕ) :
    Subgroup.closure ({xG k m n, yG k m n} : Set ↥(groupG k m n)) = ⊤ := by
  rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype, coe_xG, coe_yG]
  rfl

/-- `groupH` is generated by `xH` and `zH` internally. -/
theorem closure_xH_zH (k m n : ℕ) :
    Subgroup.closure ({xH k m n, zH k m n} : Set ↥(groupH k m n)) = ⊤ := by
  rw [← Subgroup.map_subtype_inj, Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
  simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.coe_subtype, coe_xH, coe_zH]
  rfl

/-- `AmbientGroup k m n` is a finite $2$-group for all $k, m, n \in \mathbb{N}$. -/
theorem isPGroup_ambientGroup (k m n : ℕ) : IsPGroup 2 (AmbientGroup k m n) := by
  have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hm0 : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  refine IsPGroup.of_card (n := k + 1 + n + m) ?_
  rw [Nat.card_prod, Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
  ring

/-- Every `groupG k m n` is a finite $2$-group. -/
theorem isPGroup_groupG (k m n : ℕ) : IsPGroup 2 ↥(groupG k m n) :=
  (isPGroup_ambientGroup k m n).to_subgroup _

/-- Every `groupH k m n` is a finite $2$-group. -/
theorem isPGroup_groupH (k m n : ℕ) : IsPGroup 2 ↥(groupH k m n) :=
  (isPGroup_ambientGroup k m n).to_subgroup _

/-- Order of `cGen n` equals $2^n$. -/
theorem orderOf_cGen (n : ℕ) : orderOf (cGen n) = 2 ^ n := by
  have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  change addOrderOf (1 : ZMod (2 ^ n)) = 2 ^ n
  rw [ZMod.addOrderOf_one]

/-- Order of `dGen m` equals $2^m$. -/
theorem orderOf_dGen (m : ℕ) : orderOf (dGen m) = 2 ^ m := orderOf_cGen m

/-- Order of `cGen n ^ 2` equals $2^{n-1}$ for $n \ge 1$. -/
theorem orderOf_cGen_sq {n : ℕ} (hn : 1 ≤ n) : orderOf (cGen n ^ 2) = 2 ^ (n - 1) := by
  rw [orderOf_pow, orderOf_cGen, Nat.gcd_eq_right (dvd_pow_self 2 (by omega))]
  nth_rw 1 [← Nat.sub_add_cancel hn, pow_succ]
  exact Nat.mul_div_cancel _ (by decide : 0 < 2)

/-- Order of `dGen m ^ 2` equals $2^{m-1}$ for $m \ge 1$. -/
theorem orderOf_dGen_sq {m : ℕ} (hm : 1 ≤ m) : orderOf (dGen m ^ 2) = 2 ^ (m - 1) :=
  orderOf_cGen_sq hm

/-- Order of `rK k` equals $2^k$. -/
theorem orderOf_rK (k : ℕ) : orderOf (rK k) = 2 ^ k := by simp [rK]

/-- Order of `rK k ^ 2` equals $2^{k-1}$ for $k \ge 1$. -/
theorem orderOf_rK_sq {k : ℕ} (hk : 1 ≤ k) : orderOf (rK k ^ 2) = 2 ^ (k - 1) := by
  rw [orderOf_pow, orderOf_rK, Nat.gcd_eq_right (dvd_pow_self 2 (by omega))]
  nth_rw 1 [← Nat.sub_add_cancel hk, pow_succ]
  exact Nat.mul_div_cancel _ (by decide : 0 < 2)

end Definitions

/-! ### 2. Structural Invariants of $G, H, M$, and Non-Isomorphism -/

section StructureInvariants

/-- Componentwise extensionality for `A × B × C`. -/
theorem prod3_ext {A B C : Type*} {x y : A × B × C}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) : x = y :=
  Prod.ext h1 (Prod.ext h2 h3)

private lemma closure_cElem_sq_dElem_sq_eq_prod (k m n : ℕ) :
    Subgroup.closure ({cElem k m n ^ 2, dElem k m n ^ 2} : Set (AmbientGroup k m n)) =
      (⊥ : Subgroup (K k)).prod
        ((Subgroup.zpowers (cGen n ^ 2)).prod (Subgroup.zpowers (dGen m ^ 2))) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨Subgroup.mem_bot.mpr (by simp), ⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · exact ⟨Subgroup.mem_bot.mpr (by simp), ⟨0, by simp⟩, ⟨1, by simp⟩⟩
  · rintro ⟨gK, gC, gD⟩ ⟨hgK, ⟨i, hi⟩, ⟨j, hj⟩⟩
    change gK = 1 at hgK; subst hgK
    have hmul : (cElem k m n ^ 2) ^ i * (dElem k m n ^ 2) ^ j = (1, gC, gD) := by
      refine prod3_ext (by simp) (by simpa using hi) (by simpa using hj)
    rw [← hmul]
    exact Subgroup.mul_mem _ (zpow_mem (Subgroup.subset_closure (by simp)) i)
      (zpow_mem (Subgroup.subset_closure (by simp)) j)

private lemma natCard_closure_cElem_sq_dElem_sq {k m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card ↥(Subgroup.closure ({cElem k m n ^ 2, dElem k m n ^ 2} :
      Set (AmbientGroup k m n))) = 2 ^ (n - 1) * 2 ^ (m - 1) := by
  rw [closure_cElem_sq_dElem_sq_eq_prod]
  let e : ↥((⊥ : Subgroup (K k)).prod
      ((Subgroup.zpowers (cGen n ^ 2)).prod (Subgroup.zpowers (dGen m ^ 2)))) ≃
      ↥(Subgroup.zpowers (cGen n ^ 2)) × ↥(Subgroup.zpowers (dGen m ^ 2)) :=
    { toFun := fun ⟨⟨_, c, d⟩, _, hc, hd⟩ ↦ (⟨c, hc⟩, ⟨d, hd⟩)
      invFun := fun ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ ↦ ⟨(1, c, d), Subgroup.mem_bot.mpr rfl, hc, hd⟩
      left_inv := fun ⟨⟨gK, c, d⟩, hgK, _, _⟩ ↦ by obtain rfl : gK = 1 := hgK; rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers,
    orderOf_cGen_sq hn, orderOf_dGen_sq hm]

private lemma mem_zpowers_sq_of_castHom_eq_zero {r : ℕ} (hr : 1 ≤ r)
    (x : Multiplicative (ZMod (2 ^ r)))
    (hx : ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) (Multiplicative.toAdd x) = 0) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod (2 ^ r)) ^ 2) := by
  have hmul : 2 ^ (r - 1) * 2 = 2 ^ r := by
    rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hr]
  have hmem := (ZMod.exact_mulCastHom_castHom 2 hmul (Multiplicative.toAdd x)).mp hx
  obtain ⟨q, hq⟩ := ZMod.intCast_surjective.exists.mp hmem
  refine ⟨q, ?_⟩
  apply Multiplicative.toAdd.injective
  simp only [toAdd_zpow, toAdd_pow, toAdd_ofAdd, ← hq, ZMod.mulCastHom_intCast]
  push_cast
  ring

private def projK (k m n : ℕ) : AmbientGroup k m n →* K k := MonoidHom.fst _ _

private lemma closure_tK_rK_top (k : ℕ) {a b : K k} (ha : a = tK k)
    (hb : rK k ∈ Subgroup.closure ({a, b} : Set (K k))) :
    Subgroup.closure ({a, b} : Set (K k)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have ht : tK k ∈ Subgroup.closure ({a, b} : Set (K k)) :=
    ha ▸ Subgroup.subset_closure (by simp)
  have hr_mem (i : ZMod (2 ^ k)) :
      DihedralGroup.r i ∈ Subgroup.closure ({a, b} : Set (K k)) := by
    rw [show DihedralGroup.r i = (rK k) ^ (ZMod.cast i : ℤ) by simp [rK, DihedralGroup.r_zpow]]
    exact zpow_mem hb _
  rcases g with i | i
  · exact hr_mem i
  · rw [show DihedralGroup.sr i = tK k * DihedralGroup.r i by simp [tK]]
    exact Subgroup.mul_mem _ ht (hr_mem i)

private def parityK {k : ℕ} (hk : 1 ≤ k) :
    K k →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  DihedralGroup.evenParityHom (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))

private def parityG {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    AmbientGroup k m n →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun g :=
    ((parityK hk g.1).1 * (parityK hk g.1).2 *
        Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
          (Multiplicative.toAdd g.2.1)),
      (parityK hk g.1).1 *
        Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
          (Multiplicative.toAdd g.2.2)))
  map_one' := by simp [Prod.ext_iff]
  map_mul' a b := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, map_add, ofAdd_add] <;>
      ac_rfl

private def parityH {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    AmbientGroup k m n →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun g :=
    ((parityK hk g.1).2 *
        Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
          (Multiplicative.toAdd g.2.1)),
      (parityK hk g.1).1 *
        Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
          (Multiplicative.toAdd g.2.2)))
  map_one' := by simp [Prod.ext_iff]
  map_mul' a b := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, map_add, ofAdd_add] <;>
      ac_rfl

private lemma groupG_le_ker_parityG {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    groupG k m n ≤ (parityG hk hm hn).ker := by
  rw [groupG_def, Subgroup.closure_le]
  rintro g (rfl | rfl) <;>
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, parityG, MonoidHom.coe_mk, OneHom.coe_mk,
      xElem_eq, yElem_eq, tK, sK, cGen, dGen, parityK, DihedralGroup.evenParityHom_sr, toAdd_ofAdd,
      toAdd_one, map_zero, map_one, ofAdd_zero, mul_one, Prod.mk_eq_one, ← ofAdd_add] <;>
    decide

private lemma groupH_le_ker_parityH {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    groupH k m n ≤ (parityH hk hm hn).ker := by
  rw [groupH_def, Subgroup.closure_le]
  rintro g (rfl | rfl) <;>
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, parityH, MonoidHom.coe_mk, OneHom.coe_mk,
      xElem_eq, zElem_eq, tK, rK, cGen, dGen, parityK, DihedralGroup.evenParityHom_sr,
      DihedralGroup.evenParityHom_r, toAdd_ofAdd, toAdd_one, map_zero, map_one, ofAdd_zero,
      mul_one, Prod.mk_eq_one, ← ofAdd_add] <;>
    decide

private lemma natCard_subgroup_of_projK {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Subgroup (AmbientGroup k m n))
    (hsurj : ((projK k m n).domRestrict S).range = ⊤)
    (hker_eq : S ⊓ (projK k m n).ker = Subgroup.closure {cElem k m n ^ 2, dElem k m n ^ 2}) :
    Nat.card ↥S = 2 ^ (n + m + k - 1) := by
  let f := (projK k m n).domRestrict S
  have hker_map : f.ker.map S.subtype = S ⊓ (projK k m n).ker := by
    ext g
    simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype, Subtype.exists,
      exists_and_right, exists_eq_right, Subgroup.mem_inf]
    exact ⟨fun ⟨hg, h⟩ ↦ ⟨hg, h⟩, fun ⟨hg, h⟩ ↦ ⟨hg, h⟩⟩
  have hker_card : Nat.card ↥f.ker = 2 ^ (n - 1) * 2 ^ (m - 1) := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective f.ker S.subtype
        Subtype.coe_injective).toEquiv, hker_map, hker_eq,
      natCard_closure_cElem_sq_dElem_sq hm hn]
  have hquot_card : Nat.card (↥S ⧸ f.ker) = 2 ^ (k + 1) := by
    have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    let e := (QuotientGroup.quotientKerEquivRange f).trans
      (MulEquiv.subgroupCongr hsurj) |>.trans Subgroup.topEquiv
    rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, pow_succ']
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker, hquot_card, hker_card, ← pow_add,
    ← pow_add]
  congr 1; omega

private lemma groupG_inf_ker_projK {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    groupG k m n ⊓ (projK k m n).ker =
      Subgroup.closure {cElem k m n ^ 2, dElem k m n ^ 2} := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro g ⟨hgG, hgK⟩
    have hg1 : g.1 = 1 := hgK
    have hp := MonoidHom.mem_ker.mp (groupG_le_ker_parityG hk hm hn hgG)
    simp only [parityG, MonoidHom.coe_mk, OneHom.coe_mk, hg1, map_one, Prod.fst_one,
      Prod.snd_one, mul_one, one_mul, Prod.mk_eq_one, ofAdd_eq_one] at hp
    rw [closure_cElem_sq_dElem_sq_eq_prod]
    exact ⟨hg1, mem_zpowers_sq_of_castHom_eq_zero hn g.2.1 hp.1,
      mem_zpowers_sq_of_castHom_eq_zero hm g.2.2 hp.2⟩
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, show cElem k m n ^ 2 = xElem k m n ^ 2 by
        refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK]]
      exact pow_mem (xElem_mem_groupG k m n) 2
    · rw [SetLike.mem_coe, show dElem k m n ^ 2 = yElem k m n ^ 2 by
        refine prod3_ext ?_ ?_ ?_ <;> simp [sq, sK]]
      exact pow_mem (yElem_mem_groupG k m n) 2
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl) <;> exact MonoidHom.mem_ker.mpr (by simp [projK])

private lemma groupH_inf_ker_projK {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    groupH k m n ⊓ (projK k m n).ker =
      Subgroup.closure {cElem k m n ^ 2, dElem k m n ^ 2} := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro g ⟨hgH, hgK⟩
    have hg1 : g.1 = 1 := hgK
    have hp := MonoidHom.mem_ker.mp (groupH_le_ker_parityH hk hm hn hgH)
    simp only [parityH, MonoidHom.coe_mk, OneHom.coe_mk, hg1, map_one, Prod.fst_one,
      Prod.snd_one, one_mul, Prod.mk_eq_one, ofAdd_eq_one] at hp
    rw [closure_cElem_sq_dElem_sq_eq_prod]
    exact ⟨hg1, mem_zpowers_sq_of_castHom_eq_zero hn g.2.1 hp.1,
      mem_zpowers_sq_of_castHom_eq_zero hm g.2.2 hp.2⟩
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, show cElem k m n ^ 2 = xElem k m n ^ 2 by
        refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK]]
      exact pow_mem (xElem_mem_groupH k m n) 2
    · have hc2 : cElem k m n ^ 2 ∈ groupH k m n := by
        rw [show cElem k m n ^ 2 = xElem k m n ^ 2 by
          refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK]]
        exact pow_mem (xElem_mem_groupH k m n) 2
      have hsq : ((xElem k m n)⁻¹ * zElem k m n) ^ 2 = (cElem k m n ^ 2)⁻¹ * dElem k m n ^ 2 := by
        refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK, rK]
      have hd2 : dElem k m n ^ 2 = cElem k m n ^ 2 * ((xElem k m n)⁻¹ * zElem k m n) ^ 2 := by
        rw [hsq, mul_inv_cancel_left]
      rw [SetLike.mem_coe, hd2]
      exact Subgroup.mul_mem _ hc2
        (pow_mem (Subgroup.mul_mem _ (inv_mem (xElem_mem_groupH k m n)) (zElem_mem_groupH k m n))
          2)
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl) <;> exact MonoidHom.mem_ker.mpr (by simp [projK])

/-- Cardinality of $G$: $|G| = 2^{n+m+k-1}$. -/
theorem natCard_groupG {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nat.card ↥(groupG k m n) = 2 ^ (n + m + k - 1) := by
  refine natCard_subgroup_of_projK (by omega) (by omega) (by omega) (groupG k m n) ?_
    (groupG_inf_ker_projK (by omega) (by omega) (by omega))
  have hts : rK k ∈ Subgroup.closure ({tK k, sK k} : Set (K k)) := by
    rw [← tK_mul_sK]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  rw [eq_top_iff, ← closure_tK_rK_top k (a := tK k) (b := sK k) rfl hts, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact ⟨xG k m n, by simp [projK]⟩
  · exact ⟨yG k m n, by simp [projK]⟩

/-- Cardinality of $H$: $|H| = 2^{n+m+k-1}$. -/
theorem natCard_groupH {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nat.card ↥(groupH k m n) = 2 ^ (n + m + k - 1) := by
  refine natCard_subgroup_of_projK (by omega) (by omega) (by omega) (groupH k m n) ?_
    (groupH_inf_ker_projK (by omega) (by omega) (by omega))
  rw [eq_top_iff, ← closure_tK_rK_top k (a := tK k) (b := rK k) rfl
    (Subgroup.subset_closure (by simp)), Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact ⟨xH k m n, by simp [projK]⟩
  · exact ⟨zH k m n, by simp [projK]⟩

/-- Commutator identity $[x, y] = (ts)^2$. -/
theorem commutatorElement_xElem_yElem (k m n : ℕ) :
    ⁅xElem k m n, yElem k m n⁆ = (tElem k m n * sElem k m n) ^ 2 := by
  refine prod3_ext ?_ ?_ ?_ <;> simp [commutatorElement_def, tK, sK, sq]

/-- Commutator identity $[z, x] = (ts)^2$. -/
theorem commutatorElement_zElem_xElem (k m n : ℕ) :
    ⁅zElem k m n, xElem k m n⁆ = (tElem k m n * sElem k m n) ^ 2 := by
  refine prod3_ext ?_ ?_ ?_ <;> simp [commutatorElement_def, tK, sK, rK, sq]

/-- Lower central series of `AmbientGroup k m n` for $j \ge 1$:
$\gamma_j(P) = \langle (ts)^{2^j} \rangle$. -/
theorem lowerCentralSeries_ambientGroup (k m n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup (AmbientGroup k m n)) j =
      Subgroup.zpowers ((tElem k m n * sElem k m n) ^ (2 ^ j)) := by
  have hprod := Subgroup.top_lowerCentralSeries_prod (G₁ := K k) (G₂ := C n × D m) j
  have hCD : Subgroup.lowerCentralSeries (⊤ : Subgroup (C n × D m)) j = ⊥ :=
    le_bot_iff.mp ((Subgroup.lowerCentralSeries_antitone ⊤ hj).trans
      (by rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_bot]))
  rw [hprod, hCD, DihedralGroup.lowerCentralSeries_top_eq_zpowers_r_two_pow hj]
  have hpow : (tElem k m n * sElem k m n) ^ (2 ^ j) =
      (DihedralGroup.r ((2 ^ j : ℕ) : ZMod (2 ^ k)), (1 : C n), (1 : D m)) := by
    refine prod3_ext ?_ (by simp) (by simp)
    rw [Prod.pow_fst, tElem_mul_sElem, rElem_eq, rK, DihedralGroup.r_pow, one_mul]
  rw [hpow]
  ext ⟨gK, gC, gD⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_zpowers_iff, Subgroup.mem_bot]
  have hzpow (a : ℤ) :
      ((DihedralGroup.r ((2 ^ j : ℕ) : ZMod (2 ^ k)), (1 : C n), (1 : D m)) ^ a) =
        (DihedralGroup.r ((2 : ZMod (2 ^ k)) ^ j * (a : ZMod (2 ^ k))),
          (1 : C n), (1 : D m)) := by
    refine prod3_ext ?_ (by simp) (by simp)
    change (DihedralGroup.r ((2 ^ j : ℕ) : ZMod (2 ^ k)) : K k) ^ a = _
    rw [DihedralGroup.r_zpow]
    push_cast
    rfl
  constructor
  · rintro ⟨⟨a, ha⟩, hCD⟩
    have hgC : gC = 1 := congrArg Prod.fst hCD
    have hgD : gD = 1 := congrArg Prod.snd hCD
    subst hgC hgD
    refine ⟨a, ?_⟩
    rw [hzpow a]
    exact prod3_ext (by rw [← DihedralGroup.r_zpow]; exact ha) rfl rfl
  · rintro ⟨a, ha⟩
    rw [hzpow a] at ha
    exact ⟨⟨a, by rw [DihedralGroup.r_zpow]; exact congrArg Prod.fst ha⟩,
      Prod.ext (congrArg (fun u : AmbientGroup k m n ↦ u.2.1) ha).symm
        (congrArg (fun u : AmbientGroup k m n ↦ u.2.2) ha).symm⟩

/-- Commutator subgroup of $P$: $P' = \langle (ts)^2 \rangle$. -/
theorem commutator_ambientGroup (k m n : ℕ) :
    commutator (AmbientGroup k m n) = Subgroup.zpowers ((tElem k m n * sElem k m n) ^ 2) := by
  simpa only [Subgroup.top_lowerCentralSeries_one, pow_one] using
    lowerCentralSeries_ambientGroup k m n le_rfl

private lemma map_subtype_lowerCentralSeries_aux (k m n : ℕ) (S : Subgroup (AmbientGroup k m n))
    (hx : xElem k m n ∈ S)
    (hcomm1 : (tElem k m n * sElem k m n) ^ 2 ∈ ⁅S, S⁆)
    {j : ℕ} (hj : 1 ≤ j) :
    (Subgroup.lowerCentralSeries (⊤ : Subgroup ↥S) j).map S.subtype =
      Subgroup.zpowers ((tElem k m n * sElem k m n) ^ (2 ^ j)) := by
  rw [Subgroup.top_subtype_lowerCentralSeries]
  refine Nat.le_induction ?_ (fun i hi ih ↦ ?_) j hj
  · rw [pow_one]
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hcomm1)
    refine (Subgroup.lowerCentralSeries_mono 1 (le_top : S ≤ ⊤)).trans ?_
    dsimp only
    rw [Subgroup.top_lowerCentralSeries_one, commutator_ambientGroup]
  · refine le_antisymm ((Subgroup.lowerCentralSeries_mono (i + 1) le_top).trans
        (lowerCentralSeries_ambientGroup k m n (by omega)).le)
      (Subgroup.zpowers_le.mpr ?_)
    rw [Subgroup.lowerCentralSeries_succ, pow_succ, pow_mul]
    have hts : (tElem k m n * sElem k m n) ^ (2 ^ i) =
        (DihedralGroup.r ((2 ^ i : ℕ) : ZMod (2 ^ k)), (1 : C n), (1 : D m)) := by
      refine prod3_ext ?_ (by simp) (by simp)
      rw [Prod.pow_fst, tElem_mul_sElem, rElem_eq, rK, DihedralGroup.r_pow, one_mul]
    have hcomm : ⁅(tElem k m n * sElem k m n) ^ (2 ^ i), xElem k m n⁆ =
        ((tElem k m n * sElem k m n) ^ (2 ^ i)) ^ 2 := by
      rw [hts]
      refine prod3_ext ?_ ?_ ?_ <;> simp [commutatorElement_def, tK, sq]
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (ih.ge (Subgroup.mem_zpowers _)) hx

/-- Lower central series of $G$ mapped to $P$: for $j \ge 1$,
$\gamma_j(G) = \langle (ts)^{2^j} \rangle$. -/
theorem map_subtype_lowerCentralSeries_groupG (k m n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (Subgroup.lowerCentralSeries (⊤ : Subgroup ↥(groupG k m n)) j).map
        (groupG k m n).subtype =
      Subgroup.zpowers ((tElem k m n * sElem k m n) ^ (2 ^ j)) :=
  map_subtype_lowerCentralSeries_aux k m n (groupG k m n) (xElem_mem_groupG k m n)
    (commutatorElement_xElem_yElem k m n ▸
      Subgroup.commutator_mem_commutator (xElem_mem_groupG k m n) (yElem_mem_groupG k m n)) hj

/-- Lower central series of $H$ mapped to $P$: for $j \ge 1$,
$\gamma_j(H) = \langle (ts)^{2^j} \rangle$. -/
theorem map_subtype_lowerCentralSeries_groupH (k m n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (Subgroup.lowerCentralSeries (⊤ : Subgroup ↥(groupH k m n)) j).map
        (groupH k m n).subtype =
      Subgroup.zpowers ((tElem k m n * sElem k m n) ^ (2 ^ j)) :=
  map_subtype_lowerCentralSeries_aux k m n (groupH k m n) (xElem_mem_groupH k m n)
    (commutatorElement_zElem_xElem k m n ▸
      Subgroup.commutator_mem_commutator (zElem_mem_groupH k m n) (xElem_mem_groupH k m n)) hj

/-- Commutator subgroup of $G$ mapped into $P$: $G' = \langle (ts)^2 \rangle$. -/
theorem map_subtype_commutator_groupG (k m n : ℕ) :
    (commutator ↥(groupG k m n)).map (groupG k m n).subtype =
      Subgroup.zpowers ((tElem k m n * sElem k m n) ^ 2) := by
  simpa only [Subgroup.top_lowerCentralSeries_one, pow_one] using
    map_subtype_lowerCentralSeries_groupG k m n le_rfl

/-- Commutator subgroup of $H$ mapped into $P$: $H' = \langle (ts)^2 \rangle$. -/
theorem map_subtype_commutator_groupH (k m n : ℕ) :
    (commutator ↥(groupH k m n)).map (groupH k m n).subtype =
      Subgroup.zpowers ((tElem k m n * sElem k m n) ^ 2) := by
  simpa only [Subgroup.top_lowerCentralSeries_one, pow_one] using
    map_subtype_lowerCentralSeries_groupH k m n le_rfl

/-- $G'$ is cyclic. -/
theorem isCyclic_commutator_groupG (k m n : ℕ) : IsCyclic ↥(commutator ↥(groupG k m n)) := by
  let e := (Subgroup.equivMapOfInjective _ (groupG k m n).subtype Subtype.coe_injective).trans
    (MulEquiv.subgroupCongr (map_subtype_commutator_groupG k m n))
  exact isCyclic_of_surjective _ e.symm.surjective

/-- $H'$ is cyclic. -/
theorem isCyclic_commutator_groupH (k m n : ℕ) : IsCyclic ↥(commutator ↥(groupH k m n)) := by
  let e := (Subgroup.equivMapOfInjective _ (groupH k m n).subtype Subtype.coe_injective).trans
    (MulEquiv.subgroupCongr (map_subtype_commutator_groupH k m n))
  exact isCyclic_of_surjective _ e.symm.surjective

/-- Order of $(ts)^2$ equals $2^{k-1}$ for $k \ge 1$. -/
theorem orderOf_tElem_mul_sElem_sq {k m n : ℕ} (hk : 1 ≤ k) :
    orderOf ((tElem k m n * sElem k m n) ^ 2) = 2 ^ (k - 1) := by
  have heq : (tElem k m n * sElem k m n) ^ 2 = (rK k ^ 2, (1 : C n), (1 : D m)) := by
    refine prod3_ext ?_ ?_ ?_ <;> simp
  rw [heq, Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_one, Nat.lcm_one_right,
    Nat.lcm_one_right, orderOf_rK_sq hk]

/-- Cardinality of $G'$ equals $2^{k-1}$. -/
theorem natCard_commutator_groupG {k m n : ℕ} (hk : 3 ≤ k) :
    Nat.card ↥(commutator ↥(groupG k m n)) = 2 ^ (k - 1) := by
  rw [Nat.card_congr (Subgroup.equivMapOfInjective _ (groupG k m n).subtype
      Subtype.coe_injective).toEquiv, map_subtype_commutator_groupG, Nat.card_zpowers,
    orderOf_tElem_mul_sElem_sq (by omega)]

/-- Cardinality of $H'$ equals $2^{k-1}$. -/
theorem natCard_commutator_groupH {k m n : ℕ} (hk : 3 ≤ k) :
    Nat.card ↥(commutator ↥(groupH k m n)) = 2 ^ (k - 1) := by
  rw [Nat.card_congr (Subgroup.equivMapOfInjective _ (groupH k m n).subtype
      Subtype.coe_injective).toEquiv, map_subtype_commutator_groupH, Nat.card_zpowers,
    orderOf_tElem_mul_sElem_sq (by omega)]

/-- Nilpotency class of $K = D_{2^{k+1}}$ equals $k$. -/
theorem nilpotencyClass_dihedralGroup {k : ℕ} (hk : 3 ≤ k) :
    Group.nilpotencyClass (K k) = k :=
  nilpotencyClass_dihedralGroup_two_pow (by omega : 2 ≤ k)

/-- Nilpotency class of $P = K \times C \times D$ equals $k$. -/
theorem nilpotencyClass_ambientGroup {k m n : ℕ} (hk : 3 ≤ k) :
    Group.nilpotencyClass (AmbientGroup k m n) = k := by
  have : Group.IsNilpotent (K k) :=
    (isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega : 2 ≤ k)).isNilpotent
  rw [Group.nilpotencyClass_prod, Group.nilpotencyClass_prod, nilpotencyClass_dihedralGroup hk]
  have hC : Group.nilpotencyClass (C n) ≤ 1 := CommGroup.nilpotencyClass_le_one
  have hD : Group.nilpotencyClass (D m) ≤ 1 := CommGroup.nilpotencyClass_le_one
  omega

private lemma nilpotencyClass_subgroup_aux {k m n : ℕ} (hk : 3 ≤ k)
    (S : Subgroup (AmbientGroup k m n))
    (hlcs : ∀ j, 1 ≤ j →
      (Subgroup.lowerCentralSeries (⊤ : Subgroup ↥S) j).map S.subtype =
        Subgroup.zpowers ((tElem k m n * sElem k m n) ^ (2 ^ j))) :
    Group.nilpotencyClass ↥S = k := by
  have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup ↥S) k = ⊥ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_bot, hlcs k (by omega), Subgroup.zpowers_eq_bot]
    refine prod3_ext ?_ ?_ ?_ <;> simp [rK]
  have hne : Subgroup.lowerCentralSeries (⊤ : Subgroup ↥S) (k - 1) ≠ ⊥ := by
    intro h
    have hmap := congrArg (Subgroup.map S.subtype) h
    rw [Subgroup.map_bot, hlcs (k - 1) (by omega), Subgroup.zpowers_eq_bot] at hmap
    have hfst := congrArg Prod.fst hmap
    rw [Prod.pow_fst] at hfst
    simp only [tElem_mul_sElem, rElem, rK, DihedralGroup.r_pow, one_mul, Prod.fst_one,
      DihedralGroup.one_def, DihedralGroup.r.injEq] at hfst
    have hdvd : 2 ^ k ∣ 2 ^ (k - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hfst
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  have : Group.IsNilpotent ↥S := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨k, hbot⟩
  have hle := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  have hnle : ¬ Group.nilpotencyClass ↥S ≤ k - 1 := by
    rwa [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
  omega

/-- Nilpotency class of $G$ equals $k$. -/
theorem nilpotencyClass_groupG {k m n : ℕ} (hk : 3 ≤ k) :
    Group.nilpotencyClass ↥(groupG k m n) = k :=
  nilpotencyClass_subgroup_aux hk (groupG k m n)
    (fun _ hj ↦ map_subtype_lowerCentralSeries_groupG k m n hj)

/-- Nilpotency class of $H$ equals $k$. -/
theorem nilpotencyClass_groupH {k m n : ℕ} (hk : 3 ≤ k) :
    Group.nilpotencyClass ↥(groupH k m n) = k :=
  nilpotencyClass_subgroup_aux hk (groupH k m n)
    (fun _ hj ↦ map_subtype_lowerCentralSeries_groupH k m n hj)

private lemma sq_mem_closure_frattiniGenerators {k m n : ℕ} (g : AmbientGroup k m n) :
    g ^ 2 ∈ Subgroup.closure
      ({(tElem k m n * sElem k m n) ^ 2, cElem k m n ^ 2, dElem k m n ^ 2} :
        Set (AmbientGroup k m n)) := by
  let S : Subgroup (AmbientGroup k m n) :=
    Subgroup.closure {(tElem k m n * sElem k m n) ^ 2, cElem k m n ^ 2, dElem k m n ^ 2}
  have hr2 : (rElem k m n) ^ 2 ∈ S := by
    rw [← tElem_mul_sElem]; exact Subgroup.subset_closure (by simp)
  have hc2 : cElem k m n ^ 2 ∈ S := Subgroup.subset_closure (by simp)
  have hd2 : dElem k m n ^ 2 ∈ S := Subgroup.subset_closure (by simp)
  have hK : (g.1 ^ 2, (1 : C n), (1 : D m)) ∈ S := by
    rcases g.1 with i | i
    · have hpow : (DihedralGroup.r i ^ 2, (1 : C n), (1 : D m)) =
          ((rElem k m n) ^ 2) ^ (ZMod.cast i : ℤ) := by
        refine prod3_ext ?_ (by simp [rElem]) (by simp [rElem])
        simp [rElem, rK, DihedralGroup.r_pow, DihedralGroup.r_zpow]
        ring_nf
      rw [hpow]
      exact zpow_mem hr2 _
    · simp only [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
      exact one_mem S
  have hC : ((1 : K k), g.2.1 ^ 2, (1 : D m)) ∈ S := by
    have hpow : ((1 : K k), g.2.1 ^ 2, (1 : D m)) =
        (cElem k m n ^ 2) ^ (ZMod.cast (Multiplicative.toAdd g.2.1) : ℤ) := by
      refine prod3_ext (by simp [cElem]) ?_ (by simp [cElem])
      apply Multiplicative.toAdd.injective; simp [sq, cElem, cGen, mul_comm]
    rw [hpow]
    exact zpow_mem hc2 _
  have hD : ((1 : K k), (1 : C n), g.2.2 ^ 2) ∈ S := by
    have hpow : ((1 : K k), (1 : C n), g.2.2 ^ 2) =
        (dElem k m n ^ 2) ^ (ZMod.cast (Multiplicative.toAdd g.2.2) : ℤ) := by
      refine prod3_ext (by simp [dElem]) (by simp [dElem]) ?_
      apply Multiplicative.toAdd.injective; simp [sq, dElem, dGen, mul_comm]
    rw [hpow]
    exact zpow_mem hd2 _
  have hmul : g ^ 2 = (g.1 ^ 2, 1, 1) * (1, g.2.1 ^ 2, 1) * (1, 1, g.2.2 ^ 2) := by
    refine prod3_ext ?_ ?_ ?_ <;> simp [sq]
  rw [hmul]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hK hC) hD

/-- Frattini subgroup of $P$: $\Phi(P) = \langle (ts)^2, c^2, d^2 \rangle$. -/
theorem frattini_ambientGroup (k m n : ℕ) :
    frattini (AmbientGroup k m n) =
      Subgroup.closure
        {(tElem k m n * sElem k m n) ^ 2, cElem k m n ^ 2, dElem k m n ^ 2} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hm0 : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  rw [(isPGroup_ambientGroup k m n).frattini_eq_top_agemo_sup_commutator, commutator_ambientGroup]
  refine le_antisymm (sup_le ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))) ?_
  · rw [Subgroup.agemo_le_iff]
    intro g _; simpa only [pow_one] using sq_mem_closure_frattiniGenerators g
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · have hc : cElem k m n ^ 2 ∈ (⊤ : Subgroup (AmbientGroup k m n)).agemo 2 1 := by
        simpa only [pow_one] using
          Subgroup.pow_mem_agemo (p := 2) (k := 1) (Subgroup.mem_top (cElem k m n))
      exact Subgroup.mem_sup_left hc
    · have hd : dElem k m n ^ 2 ∈ (⊤ : Subgroup (AmbientGroup k m n)).agemo 2 1 := by
        simpa only [pow_one] using
          Subgroup.pow_mem_agemo (p := 2) (k := 1) (Subgroup.mem_top (dElem k m n))
      exact Subgroup.mem_sup_left hd

private lemma map_subtype_frattini_aux (k m n : ℕ) (S : Subgroup (AmbientGroup k m n))
    (hS : IsPGroup 2 ↥S)
    (hcomm : (commutator ↥S).map S.subtype = Subgroup.zpowers ((tElem k m n * sElem k m n) ^ 2))
    (hc2 : cElem k m n ^ 2 ∈ S.agemo 2 1 ⊔ Subgroup.zpowers ((tElem k m n * sElem k m n) ^ 2))
    (hd2 : dElem k m n ^ 2 ∈ S.agemo 2 1 ⊔ Subgroup.zpowers ((tElem k m n * sElem k m n) ^ 2)) :
    (frattini ↥S).map S.subtype =
      Subgroup.closure
        {(tElem k m n * sElem k m n) ^ 2, cElem k m n ^ 2, dElem k m n ^ 2} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk0 : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  have hm0 : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hn0 : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
  rw [hS.frattini_eq_top_agemo_sup_commutator, Subgroup.map_sup, Subgroup.map_agemo,
    Subgroup.map_top, Subgroup.range_subtype, hcomm]
  refine le_antisymm (sup_le ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))) ?_
  · rw [Subgroup.agemo_le_iff]
    intro g _; simpa only [pow_one] using sq_mem_closure_frattiniGenerators g
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    exacts [Subgroup.mem_sup_right (Subgroup.mem_zpowers _), hc2, hd2]

/-- Frattini subgroup of $G$ mapped into $P$: $\Phi(G) = \langle (ts)^2, c^2, d^2 \rangle$. -/
theorem map_subtype_frattini_groupG (k m n : ℕ) :
    (frattini ↥(groupG k m n)).map (groupG k m n).subtype =
      Subgroup.closure
        {(tElem k m n * sElem k m n) ^ 2, cElem k m n ^ 2, dElem k m n ^ 2} := by
  refine map_subtype_frattini_aux k m n (groupG k m n) (isPGroup_groupG k m n)
    (map_subtype_commutator_groupG k m n) ?_ ?_
  · rw [show cElem k m n ^ 2 = xElem k m n ^ 2 by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK]]
    have hx : xElem k m n ^ 2 ∈ (groupG k m n).agemo 2 1 := by
      simpa only [pow_one] using Subgroup.pow_mem_agemo (p := 2) (k := 1) (xElem_mem_groupG k m n)
    exact Subgroup.mem_sup_left hx
  · rw [show dElem k m n ^ 2 = yElem k m n ^ 2 by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq, sK]]
    have hy : yElem k m n ^ 2 ∈ (groupG k m n).agemo 2 1 := by
      simpa only [pow_one] using Subgroup.pow_mem_agemo (p := 2) (k := 1) (yElem_mem_groupG k m n)
    exact Subgroup.mem_sup_left hy

/-- Frattini subgroup of $H$ mapped into $P$: $\Phi(H) = \langle (ts)^2, c^2, d^2 \rangle$. -/
theorem map_subtype_frattini_groupH (k m n : ℕ) :
    (frattini ↥(groupH k m n)).map (groupH k m n).subtype =
      Subgroup.closure
        {(tElem k m n * sElem k m n) ^ 2, cElem k m n ^ 2, dElem k m n ^ 2} := by
  refine map_subtype_frattini_aux k m n (groupH k m n) (isPGroup_groupH k m n)
    (map_subtype_commutator_groupH k m n) ?_ ?_
  · rw [show cElem k m n ^ 2 = xElem k m n ^ 2 by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK]]
    have hx : xElem k m n ^ 2 ∈ (groupH k m n).agemo 2 1 := by
      simpa only [pow_one] using Subgroup.pow_mem_agemo (p := 2) (k := 1) (xElem_mem_groupH k m n)
    exact Subgroup.mem_sup_left hx
  · have hz2 : zElem k m n ^ 2 = (tElem k m n * sElem k m n) ^ 2 * dElem k m n ^ 2 := by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq]
    have hd2 : dElem k m n ^ 2 = ((tElem k m n * sElem k m n) ^ 2)⁻¹ * zElem k m n ^ 2 := by
      rw [hz2, inv_mul_cancel_left]
    rw [hd2]
    have hz : zElem k m n ^ 2 ∈ (groupH k m n).agemo 2 1 := by
      simpa only [pow_one] using Subgroup.pow_mem_agemo (p := 2) (k := 1) (zElem_mem_groupH k m n)
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (inv_mem (Subgroup.mem_zpowers _)))
      (Subgroup.mem_sup_left hz)

private lemma subgroupM_eq_prod (k m n : ℕ) :
    subgroupM k m n = (TauCeti.dihedralRotations (2 ^ k)).prod ⊤ := by
  refine le_antisymm ?_ ?_
  · rw [subgroupM_def, Subgroup.closure_le]
    rintro g (rfl | rfl | rfl) <;>
      simp [Subgroup.mem_prod, TauCeti.mem_dihedralRotations_iff, rK]
  · rintro ⟨gK, gC, gD⟩ ⟨hgK, -⟩
    obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hgK
    have hr : rElem k m n ∈ subgroupM k m n := by
      rw [← tElem_mul_sElem]; exact Subgroup.subset_closure (by simp)
    have hmul : (DihedralGroup.r i, gC, gD) =
        rElem k m n ^ (ZMod.cast i : ℤ) *
          cElem k m n ^ (ZMod.cast (Multiplicative.toAdd gC) : ℤ) *
          dElem k m n ^ (ZMod.cast (Multiplicative.toAdd gD) : ℤ) := by
      refine prod3_ext ?_ ?_ ?_
      · simp [rK, DihedralGroup.r_zpow]
      · apply Multiplicative.toAdd.injective; simp [cGen]
      · apply Multiplicative.toAdd.injective; simp [dGen]
    rw [hmul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (zpow_mem hr _)
      (zpow_mem (Subgroup.subset_closure (by simp)) _))
      (zpow_mem (Subgroup.subset_closure (by simp)) _)

/-- $M = \langle ts, c, d \rangle$ is abelian. -/
theorem isMulCommutative_subgroupM (k m n : ℕ) : IsMulCommutative ↥(subgroupM k m n) := by
  rw [subgroupM_eq_prod]
  refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩⟩
  obtain ⟨ia, hia⟩ := TauCeti.mem_dihedralRotations_iff.mp ha.1
  obtain ⟨ib, hib⟩ := TauCeti.mem_dihedralRotations_iff.mp hb.1
  refine prod3_ext ?_ (mul_comm _ _) (mul_comm _ _)
  simp [hia, hib, add_comm]

private def parityM (k m n : ℕ) : AmbientGroup k m n →* Multiplicative (ZMod 2) :=
  (TauCeti.dihedralReflectionParity (2 ^ k)).comp (projK k m n)

private lemma ker_parityM (k m n : ℕ) : (parityM k m n).ker = subgroupM k m n := by
  rw [subgroupM_eq_prod]
  ext ⟨gK, gC, gD⟩
  rcases gK with i | i <;>
    simp [parityM, projK, Subgroup.mem_prod, TauCeti.mem_dihedralRotations_iff]

/-- $M$ has index $2$ in $P$. -/
theorem index_subgroupM (k m n : ℕ) : (subgroupM k m n).index = 2 := by
  have hsurj : Function.Surjective (parityM k m n) := fun y ↦ by
    rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨tElem k m n, by simp [parityM, projK, tK]⟩
  rw [← ker_parityM, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
  simp

/-- $M$ is a maximal subgroup of $P$. -/
theorem isCoatom_subgroupM (k m n : ℕ) : IsCoatom (subgroupM k m n) :=
  Subgroup.isCoatom_of_index_prime (by rw [index_subgroupM]; exact Nat.prime_two)

private lemma isMulCommutative_subgroupM_subgroupOf_aux (k m n : ℕ)
    (S : Subgroup (AmbientGroup k m n)) :
    IsMulCommutative ↥((subgroupM k m n).subgroupOf S) := by
  have hcomm := isMulCommutative_subgroupM k m n
  let f : ↥((subgroupM k m n).subgroupOf S) →* ↥(subgroupM k m n) :=
    { toFun := fun g ↦ ⟨g.1.1, g.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext (congrArg (fun u : ↥(subgroupM k m n) ↦ u.1)
    (hcomm.is_comm.comm (f a) (f b))))⟩⟩

private lemma index_subgroupM_subgroupOf_aux (k m n : ℕ)
    (S : Subgroup (AmbientGroup k m n)) (hx : xElem k m n ∈ S) :
    ((subgroupM k m n).subgroupOf S).index = 2 := by
  let f := (parityM k m n).domRestrict S
  have hker : f.ker = (subgroupM k m n).subgroupOf S := by
    ext g; simp [f, ← ker_parityM, Subgroup.mem_subgroupOf]
  have hsurj : Function.Surjective f := fun y ↦ by
    rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨⟨xElem k m n, hx⟩, by simp [f, parityM, projK, tK]⟩
  rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj]
  simp

/-- $G \cap M$ is abelian. -/
theorem isMulCommutative_subgroupM_subgroupOf_groupG (k m n : ℕ) :
    IsMulCommutative ↥((subgroupM k m n).subgroupOf (groupG k m n)) :=
  isMulCommutative_subgroupM_subgroupOf_aux k m n (groupG k m n)

/-- $G \cap M$ has index $2$ in $G$. -/
theorem index_subgroupM_subgroupOf_groupG (k m n : ℕ) :
    ((subgroupM k m n).subgroupOf (groupG k m n)).index = 2 :=
  index_subgroupM_subgroupOf_aux k m n (groupG k m n) (xElem_mem_groupG k m n)

/-- $G \cap M$ is a maximal subgroup of $G$. -/
theorem isCoatom_subgroupM_subgroupOf_groupG (k m n : ℕ) :
    IsCoatom ((subgroupM k m n).subgroupOf (groupG k m n)) :=
  Subgroup.isCoatom_of_index_prime
    (by rw [index_subgroupM_subgroupOf_groupG]; exact Nat.prime_two)

/-- $H \cap M$ is abelian. -/
theorem isMulCommutative_subgroupM_subgroupOf_groupH (k m n : ℕ) :
    IsMulCommutative ↥((subgroupM k m n).subgroupOf (groupH k m n)) :=
  isMulCommutative_subgroupM_subgroupOf_aux k m n (groupH k m n)

/-- $H \cap M$ has index $2$ in $H$. -/
theorem index_subgroupM_subgroupOf_groupH (k m n : ℕ) :
    ((subgroupM k m n).subgroupOf (groupH k m n)).index = 2 :=
  index_subgroupM_subgroupOf_aux k m n (groupH k m n) (xElem_mem_groupH k m n)

/-- $H \cap M$ is a maximal subgroup of $H$. -/
theorem isCoatom_subgroupM_subgroupOf_groupH (k m n : ℕ) :
    IsCoatom ((subgroupM k m n).subgroupOf (groupH k m n)) :=
  Subgroup.isCoatom_of_index_prime
    (by rw [index_subgroupM_subgroupOf_groupH]; exact Nat.prime_two)

/-- Explicit generators of $G \cap M$: $G \cap M = \langle xy, c^2, d^2 \rangle$. -/
theorem groupG_inf_subgroupM {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    groupG k m n ⊓ subgroupM k m n =
      Subgroup.closure {xElem k m n * yElem k m n, cElem k m n ^ 2, dElem k m n ^ 2} := by
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hc2 : cElem k m n ^ 2 ∈ groupG k m n ⊓ subgroupM k m n := by
    refine ⟨?_, pow_mem (by rw [subgroupM_def]; exact Subgroup.subset_closure (by simp)) 2⟩
    rw [show cElem k m n ^ 2 = xElem k m n ^ 2 by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK]]
    exact pow_mem (xElem_mem_groupG k m n) 2
  have hd2 : dElem k m n ^ 2 ∈ groupG k m n ⊓ subgroupM k m n := by
    refine ⟨?_, pow_mem (by rw [subgroupM_def]; exact Subgroup.subset_closure (by simp)) 2⟩
    rw [show dElem k m n ^ 2 = yElem k m n ^ 2 by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq, sK]]
    exact pow_mem (yElem_mem_groupG k m n) 2
  have hxy : xElem k m n * yElem k m n ∈ groupG k m n ⊓ subgroupM k m n := by
    refine ⟨Subgroup.mul_mem _ (xElem_mem_groupG k m n) (yElem_mem_groupG k m n), ?_⟩
    rw [subgroupM_eq_prod]
    refine ⟨?_, trivial⟩
    change (xElem k m n * yElem k m n).1 ∈ TauCeti.dihedralRotations (2 ^ k)
    rw [Prod.fst_mul, xElem_eq, yElem_eq, tK_mul_sK, TauCeti.mem_dihedralRotations_iff]
    exact ⟨1, rfl⟩
  refine le_antisymm ?_ ?_
  · intro g hg
    have hgG : g ∈ groupG k m n := (Subgroup.mem_inf.mp hg).1
    have hgM : g ∈ subgroupM k m n := (Subgroup.mem_inf.mp hg).2
    let j : ℤ := ZMod.cast (Multiplicative.toAdd g.2.1)
    let C0 : Subgroup (AmbientGroup k m n) :=
      Subgroup.closure {xElem k m n * yElem k m n, cElem k m n ^ 2, dElem k m n ^ 2}
    have hxy_mem : xElem k m n * yElem k m n ∈ C0 := Subgroup.subset_closure (by simp)
    have hc2_mem : cElem k m n ^ 2 ∈ C0 := Subgroup.subset_closure (by simp)
    have hd2_mem : dElem k m n ^ 2 ∈ C0 := Subgroup.subset_closure (by simp)
    let q : AmbientGroup k m n := g * ((xElem k m n * yElem k m n) ^ j)⁻¹
    have hqG : q ∈ groupG k m n :=
      (groupG k m n).mul_mem hgG ((groupG k m n).inv_mem ((groupG k m n).zpow_mem hxy.1 j))
    have hqM : q ∈ subgroupM k m n :=
      (subgroupM k m n).mul_mem hgM
        ((subgroupM k m n).inv_mem ((subgroupM k m n).zpow_mem hxy.2 j))
    rw [subgroupM_eq_prod] at hqM
    obtain ⟨i', hi'⟩ := TauCeti.mem_dihedralRotations_iff.mp hqM.1
    have hqC : q.2.1 = 1 := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (g.2.1 * ((xElem k m n * yElem k m n).2.1 ^ j)⁻¹) = 0
      simp only [Prod.snd_mul, Prod.fst_mul, xElem_eq, yElem_eq, mul_one, toAdd_mul, toAdd_inv,
        toAdd_zpow, cGen, toAdd_ofAdd, zsmul_eq_mul, j, ZMod.intCast_zmod_cast, add_neg_cancel]
    have hp := MonoidHom.mem_ker.mp (groupG_le_ker_parityG hk1 hm1 hn1 hqG)
    simp only [parityG, MonoidHom.coe_mk, OneHom.coe_mk, hi', hqC, toAdd_one, map_zero,
      ofAdd_zero, mul_one, Prod.mk_eq_one] at hp
    have hi'_even : ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2) i' = 0 := by
      simpa [parityK, DihedralGroup.evenParityHom_r] using hp.1
    have hqD_even : ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
        (Multiplicative.toAdd q.2.2) = 0 := by
      have h1 : (parityK hk1 (DihedralGroup.r i')).1 = 1 := by
        simpa [parityK, DihedralGroup.evenParityHom_r] using hi'_even
      simpa [h1] using hp.2
    have hmulK : 2 ^ (k - 1) * 2 = 2 ^ k := by
      rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hk1]
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective.exists.mp
      ((ZMod.exact_mulCastHom_castHom 2 hmulK i').mp hi'_even)
    have hr2_mem : (rK k ^ 2, (1 : C n), (1 : D m)) ∈ C0 := by
      have heq : (rK k ^ 2, (1 : C n), (1 : D m)) =
          (xElem k m n * yElem k m n) ^ 2 * (cElem k m n ^ 2)⁻¹ * (dElem k m n ^ 2)⁻¹ := by
        refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK, sK, rK]
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (pow_mem hxy_mem 2) (inv_mem hc2_mem))
        (inv_mem hd2_mem)
    have hqK_mem : (q.1, (1 : C n), (1 : D m)) ∈ C0 := by
      have heq : (q.1, (1 : C n), (1 : D m)) = (rK k ^ 2, (1 : C n), (1 : D m)) ^ a := by
        refine prod3_ext ?_ (by simp) (by simp)
        change q.1 = (rK k ^ 2) ^ a
        rw [hi', rK, ← zpow_natCast, ← zpow_mul, DihedralGroup.r_zpow]
        congr 1
        rw [← ha, ZMod.mulCastHom_intCast]
        push_cast; ring
      rw [heq]
      exact zpow_mem hr2_mem _
    have hqD_mem : ((1 : K k), (1 : C n), q.2.2) ∈ C0 := by
      obtain ⟨b, hb⟩ := mem_zpowers_sq_of_castHom_eq_zero hm1 q.2.2 hqD_even
      have heq : ((1 : K k), (1 : C n), q.2.2) = (dElem k m n ^ 2) ^ b := by
        refine prod3_ext (by simp) (by simp) ?_
        exact hb.symm
      rw [heq]
      exact zpow_mem hd2_mem _
    have hq_eq : q = (q.1, (1 : C n), (1 : D m)) * ((1 : K k), (1 : C n), q.2.2) :=
      prod3_ext (by simp) (by simp [hqC]) (by simp)
    have hg_eq : g = q * (xElem k m n * yElem k m n) ^ j := (inv_mul_cancel_right _ _).symm
    rw [hg_eq, hq_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hqK_mem hqD_mem) (zpow_mem hxy_mem j)
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl); exacts [hxy, hc2, hd2]

/-- Explicit generators of $H \cap M$: $H \cap M = \langle z, c^2, d^2 \rangle$. -/
theorem groupH_inf_subgroupM {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    groupH k m n ⊓ subgroupM k m n =
      Subgroup.closure {zElem k m n, cElem k m n ^ 2, dElem k m n ^ 2} := by
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hc2 : cElem k m n ^ 2 ∈ groupH k m n ⊓ subgroupM k m n := by
    refine ⟨?_, pow_mem (by rw [subgroupM_def]; exact Subgroup.subset_closure (by simp)) 2⟩
    rw [show cElem k m n ^ 2 = xElem k m n ^ 2 by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq, tK]]
    exact pow_mem (xElem_mem_groupH k m n) 2
  have hd2 : dElem k m n ^ 2 ∈ groupH k m n ⊓ subgroupM k m n := by
    refine ⟨?_, pow_mem (by rw [subgroupM_def]; exact Subgroup.subset_closure (by simp)) 2⟩
    have hz2 : zElem k m n ^ 2 = (tElem k m n * sElem k m n) ^ 2 * dElem k m n ^ 2 := by
      refine prod3_ext ?_ ?_ ?_ <;> simp [sq]
    have hcomm : (tElem k m n * sElem k m n) ^ 2 ∈ groupH k m n := by
      rw [← commutatorElement_zElem_xElem, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (zElem_mem_groupH k m n) (xElem_mem_groupH k m n))
        (inv_mem (zElem_mem_groupH k m n))) (inv_mem (xElem_mem_groupH k m n))
    rw [show dElem k m n ^ 2 = ((tElem k m n * sElem k m n) ^ 2)⁻¹ * zElem k m n ^ 2 by
      rw [hz2, inv_mul_cancel_left]]
    exact Subgroup.mul_mem _ (inv_mem hcomm) (pow_mem (zElem_mem_groupH k m n) 2)
  have hz : zElem k m n ∈ groupH k m n ⊓ subgroupM k m n := by
    refine ⟨zElem_mem_groupH k m n, ?_⟩
    rw [subgroupM_eq_prod]
    refine ⟨?_, trivial⟩
    change (zElem k m n).1 ∈ TauCeti.dihedralRotations (2 ^ k)
    rw [zElem_eq, TauCeti.mem_dihedralRotations_iff]
    exact ⟨1, rfl⟩
  refine le_antisymm ?_ ?_
  · intro g hg
    have hgH : g ∈ groupH k m n := (Subgroup.mem_inf.mp hg).1
    have hgM : g ∈ subgroupM k m n := (Subgroup.mem_inf.mp hg).2
    rw [subgroupM_eq_prod] at hgM
    obtain ⟨i, hiK⟩ := TauCeti.mem_dihedralRotations_iff.mp hgM.1
    let C0 : Subgroup (AmbientGroup k m n) :=
      Subgroup.closure {zElem k m n, cElem k m n ^ 2, dElem k m n ^ 2}
    have hz_mem : zElem k m n ∈ C0 := Subgroup.subset_closure (by simp)
    have hc2_mem : cElem k m n ^ 2 ∈ C0 := Subgroup.subset_closure (by simp)
    have hd2_mem : dElem k m n ^ 2 ∈ C0 := Subgroup.subset_closure (by simp)
    let j : ℤ := ZMod.cast i
    let q : AmbientGroup k m n := g * (zElem k m n ^ j)⁻¹
    have hqH : q ∈ groupH k m n :=
      (groupH k m n).mul_mem hgH (inv_mem (zpow_mem (zElem_mem_groupH k m n) j))
    have hqK : q.1 = 1 := by
      change g.1 * ((zElem k m n).1 ^ j)⁻¹ = 1
      rw [hiK, zElem_eq]
      simp [rK, DihedralGroup.r_zpow, j]
    have hp := MonoidHom.mem_ker.mp (groupH_le_ker_parityH hk1 hm1 hn1 hqH)
    simp only [parityH, MonoidHom.coe_mk, OneHom.coe_mk, hqK, map_one, Prod.fst_one,
      Prod.snd_one, one_mul, Prod.mk_eq_one, ofAdd_eq_one] at hp
    have hqC_mem : ((1 : K k), q.2.1, (1 : D m)) ∈ C0 := by
      obtain ⟨a, ha⟩ := mem_zpowers_sq_of_castHom_eq_zero hn1 q.2.1 hp.1
      have heq : ((1 : K k), q.2.1, (1 : D m)) = (cElem k m n ^ 2) ^ a := by
        refine prod3_ext (by simp) ha.symm (by simp)
      rw [heq]
      exact zpow_mem hc2_mem _
    have hqD_mem : ((1 : K k), (1 : C n), q.2.2) ∈ C0 := by
      obtain ⟨b, hb⟩ := mem_zpowers_sq_of_castHom_eq_zero hm1 q.2.2 hp.2
      have heq : ((1 : K k), (1 : C n), q.2.2) = (dElem k m n ^ 2) ^ b := by
        refine prod3_ext (by simp) (by simp) hb.symm
      rw [heq]
      exact zpow_mem hd2_mem _
    have hq_eq : q = ((1 : K k), q.2.1, (1 : D m)) * ((1 : K k), (1 : C n), q.2.2) :=
      prod3_ext (by simp [hqK]) (by simp) (by simp)
    have hg_eq : g = q * zElem k m n ^ j := (inv_mul_cancel_right _ _).symm
    rw [hg_eq, hq_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hqC_mem hqD_mem) (zpow_mem hz_mem j)
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl); exacts [hz, hc2, hd2]

private def subgroupM_subgroupOf_equiv_inf {k m n : ℕ} (S : Subgroup (AmbientGroup k m n)) :
    ↥((subgroupM k m n).subgroupOf S) ≃* ↥(S ⊓ subgroupM k m n) :=
  { toFun := fun g ↦ ⟨g.1.1, g.1.2, g.2⟩
    invFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, g.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }

/-- Exponent of $G \cap M$ equals $2^n$. -/
theorem exponent_subgroupM_subgroupOf_groupG {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Monoid.exponent ↥((subgroupM k m n).subgroupOf (groupG k m n)) = 2 ^ n := by
  rw [Monoid.exponent_eq_of_mulEquiv (subgroupM_subgroupOf_equiv_inf (groupG k m n))]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨g, hgG, hgM⟩
    apply Subtype.ext
    change g ^ (2 ^ n) = 1
    rw [subgroupM_eq_prod] at hgM
    obtain ⟨i, hiK⟩ := TauCeti.mem_dihedralRotations_iff.mp hgM.1
    have hdvdK : 2 ^ k ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
    have hdvdM : 2 ^ m ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
    refine prod3_ext ?_ ?_ ?_
    · rw [Prod.pow_fst, hiK, DihedralGroup.r_pow, Prod.fst_one, DihedralGroup.one_def,
        DihedralGroup.r.injEq]
      obtain ⟨q, hq⟩ := hdvdK
      rw [hq, Nat.cast_mul, mul_comm, mul_assoc, ZMod.natCast_self, zero_mul]
    · rw [Prod.pow_snd, Prod.pow_fst, Prod.snd_one, Prod.fst_one, ← orderOf_dvd_iff_pow_eq_one]
      have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
      simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using orderOf_dvd_natCard g.2.1
    · rw [Prod.pow_snd, Prod.pow_snd, Prod.snd_one, Prod.snd_one, ← orderOf_dvd_iff_pow_eq_one]
      have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
      refine dvd_trans ?_ hdvdM
      simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using orderOf_dvd_natCard g.2.2
  · have hxy_mem : xElem k m n * yElem k m n ∈ groupG k m n ⊓ subgroupM k m n := by
      rw [groupG_inf_subgroupM hk hmk hnm]
      exact Subgroup.subset_closure (by simp)
    have hord : orderOf (⟨xElem k m n * yElem k m n, hxy_mem⟩ :
        ↥(groupG k m n ⊓ subgroupM k m n)) = 2 ^ n := by
      rw [← orderOf_injective (groupG k m n ⊓ subgroupM k m n).subtype Subtype.coe_injective
        ⟨xElem k m n * yElem k m n, hxy_mem⟩]
      change orderOf (xElem k m n * yElem k m n) = 2 ^ n
      rw [show xElem k m n * yElem k m n = (rK k, cGen n, dGen m) by
        refine prod3_ext ?_ ?_ ?_ <;> simp,
        Prod.orderOf, Prod.orderOf, orderOf_rK, orderOf_cGen, orderOf_dGen]
      rw [Nat.lcm_eq_left (pow_dvd_pow 2 (by omega)), Nat.lcm_eq_right (pow_dvd_pow 2 (by omega))]
    calc 2 ^ n = orderOf (⟨xElem k m n * yElem k m n, hxy_mem⟩ :
        ↥(groupG k m n ⊓ subgroupM k m n)) := hord.symm
      _ ∣ Monoid.exponent ↥(groupG k m n ⊓ subgroupM k m n) := Monoid.order_dvd_exponent _

/-- Exponent of $H \cap M$ equals $2^{n-1}$. -/
theorem exponent_subgroupM_subgroupOf_groupH {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Monoid.exponent ↥((subgroupM k m n).subgroupOf (groupH k m n)) = 2 ^ (n - 1) := by
  rw [Monoid.exponent_eq_of_mulEquiv (subgroupM_subgroupOf_equiv_inf (groupH k m n))]
  have hcomm_sub := isMulCommutative_subgroupM_subgroupOf_groupH k m n
  have hcomm_mem : ∀ a b, a ∈ groupH k m n ⊓ subgroupM k m n →
      b ∈ groupH k m n ⊓ subgroupM k m n → Commute a b := fun a b ha hb ↦ by
    let a' : ↥((subgroupM k m n).subgroupOf (groupH k m n)) :=
      ⟨⟨a, (Subgroup.mem_inf.mp ha).1⟩, (Subgroup.mem_inf.mp ha).2⟩
    let b' : ↥((subgroupM k m n).subgroupOf (groupH k m n)) :=
      ⟨⟨b, (Subgroup.mem_inf.mp hb).1⟩, (Subgroup.mem_inf.mp hb).2⟩
    exact congrArg (fun x : ↥((subgroupM k m n).subgroupOf (groupH k m n)) ↦ x.1.1)
      (hcomm_sub.is_comm.comm a' b')
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    have hpow_le : ∀ g ∈ groupH k m n ⊓ subgroupM k m n, g ^ (2 ^ (n - 1)) = 1 := by
      intro g hg
      rw [groupH_inf_subgroupM hk hmk hnm] at hg
      refine Subgroup.closure_induction ?_ (one_pow _) ?_ ?_ hg
      · rintro x (rfl | rfl | rfl)
        · refine prod3_ext ?_ ?_ ?_
          · rw [Prod.pow_fst, zElem_eq, Prod.fst_one, ← orderOf_dvd_iff_pow_eq_one, orderOf_rK]
            exact pow_dvd_pow 2 (by omega)
          · simp
          · rw [Prod.pow_snd, Prod.pow_snd, zElem_eq, Prod.snd_one, Prod.snd_one,
              ← orderOf_dvd_iff_pow_eq_one, orderOf_dGen]
            exact pow_dvd_pow 2 (by omega)
        · rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
          refine prod3_ext ?_ ?_ ?_ <;> simp [← orderOf_dvd_iff_pow_eq_one, orderOf_cGen]
        · have hdvdM : 2 ^ m ∣ 2 * 2 ^ (n - 1) :=
            dvd_trans (pow_dvd_pow 2 (by omega)) (dvd_mul_left _ _)
          rw [← pow_mul]
          refine prod3_ext (by simp) (by simp) ?_
          rw [Prod.pow_snd, Prod.pow_snd, dElem_eq, Prod.snd_one, Prod.snd_one,
            ← orderOf_dvd_iff_pow_eq_one, orderOf_dGen]
          exact hdvdM
      · intro a b ha hb iha ihb
        rw [← groupH_inf_subgroupM hk hmk hnm] at ha hb
        rw [(hcomm_mem a b ha hb).mul_pow, iha, ihb, mul_one]
      · intro a _ iha
        rw [inv_pow, iha, inv_one]
    intro x
    exact Subtype.ext (by simpa using hpow_le x.1 x.2)
  · have hc2_mem : cElem k m n ^ 2 ∈ groupH k m n ⊓ subgroupM k m n := by
      rw [groupH_inf_subgroupM hk hmk hnm]
      exact Subgroup.subset_closure (by simp)
    have hord : orderOf (⟨cElem k m n ^ 2, hc2_mem⟩ :
        ↥(groupH k m n ⊓ subgroupM k m n)) = 2 ^ (n - 1) := by
      rw [← orderOf_injective (groupH k m n ⊓ subgroupM k m n).subtype Subtype.coe_injective
        ⟨cElem k m n ^ 2, hc2_mem⟩]
      change orderOf (cElem k m n ^ 2) = 2 ^ (n - 1)
      rw [show cElem k m n ^ 2 = ((1 : K k), cGen n ^ 2, (1 : D m)) by
        refine prod3_ext ?_ ?_ ?_ <;> simp [sq],
        Prod.orderOf, Prod.orderOf, orderOf_one, orderOf_cGen_sq (by omega)]
      simp [Nat.lcm_one_right, Nat.lcm_one_left]
    calc 2 ^ (n - 1) = orderOf (⟨cElem k m n ^ 2, hc2_mem⟩ :
        ↥(groupH k m n ⊓ subgroupM k m n)) := hord.symm
      _ ∣ Monoid.exponent ↥(groupH k m n ⊓ subgroupM k m n) := Monoid.order_dvd_exponent _

private lemma nilpotencyClass_le_two_of_ne_of_index_eq_two_of_isMulCommutative
    {X : Type*} [Group X] {A B : Subgroup X}
    (hAidx : A.index = 2) (hBidx : B.index = 2)
    (hAcomm : IsMulCommutative ↥A) (hBcomm : IsMulCommutative ↥B) (hne : A ≠ B) :
    Group.nilpotencyClass X ≤ 2 := by
  have : A.Normal := Subgroup.normal_of_index_eq_two hAidx
  have : B.Normal := Subgroup.normal_of_index_eq_two hBidx
  have hsup : A ⊔ B = ⊤ := by
    have hco : IsCoatom A := Subgroup.isCoatom_of_index_prime (by rw [hAidx]; exact Nat.prime_two)
    refine hco.2 (A ⊔ B) (lt_of_le_of_ne le_sup_left ?_)
    intro heq
    have hBA : B ≤ A := le_sup_right.trans heq.symm.le
    have hrel := Subgroup.relIndex_mul_index hBA
    rw [hBidx, hAidx, Nat.mul_eq_right (by decide)] at hrel
    exact hne (le_antisymm (Subgroup.relIndex_eq_one.mp hrel) hBA)
  have hinf_center : A ⊓ B ≤ Subgroup.center X := by
    intro x ⟨hxA, hxB⟩
    rw [Subgroup.mem_center_iff]
    have hcent : A ⊔ B ≤ Subgroup.centralizer {x} := by
      refine sup_le ?_ ?_
      · intro a ha
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨a, ha⟩ ⟨x, hxA⟩)
      · intro b hb
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact congrArg Subtype.val (hBcomm.is_comm.comm ⟨b, hb⟩ ⟨x, hxB⟩)
    rw [hsup] at hcent
    exact fun g ↦ Subgroup.mem_centralizer_singleton_iff.mp (hcent (Subgroup.mem_top g))
  have hcomm_quot : IsMulCommutative (X ⧸ (A ⊓ B)) := by
    let f : X →* (X ⧸ A) × (X ⧸ B) := (QuotientGroup.mk' A).prod (QuotientGroup.mk' B)
    have hker : f.ker = A ⊓ B := by
      rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    let e : X ⧸ (A ⊓ B) ≃* f.range :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange f)
    have hA_card : Nat.card (X ⧸ A) = 2 := by rw [← Subgroup.index_eq_card, hAidx]
    have hB_card : Nat.card (X ⧸ B) = 2 := by rw [← Subgroup.index_eq_card, hBidx]
    have hcycA : IsCyclic (X ⧸ A) := isCyclic_of_prime_card (p := 2) hA_card
    have hcycB : IsCyclic (X ⧸ B) := isCyclic_of_prime_card (p := 2) hB_card
    have hcommProd : IsMulCommutative ((X ⧸ A) × (X ⧸ B)) :=
      ⟨⟨fun u v ↦ Prod.ext (hcycA.isMulCommutative.is_comm.comm u.1 v.1)
        (hcycB.isMulCommutative.is_comm.comm u.2 v.2)⟩⟩
    exact ⟨⟨fun x y ↦ e.injective (by
      rw [map_mul, map_mul]
      exact Subtype.ext (hcommProd.is_comm.comm (e x).1 (e y).1))⟩⟩
  have hcomm_le : commutator X ≤ Subgroup.center X :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm_quot).trans hinf_center
  have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup X) 2 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one, ← le_bot_iff]
    exact (Subgroup.commutator_mono_left hcomm_le).trans (Subgroup.commutator_center_left ⊤).le
  have : Group.IsNilpotent X := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, hbot⟩
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot

/-- Uniqueness of the index-$2$ abelian subgroup of $G$: every index-$2$ abelian subgroup of $G$
equals $G \cap M$. -/
theorem eq_subgroupM_subgroupOf_groupG {k m n : ℕ} (hk : 3 ≤ k)
    {A : Subgroup ↥(groupG k m n)} (hAidx : A.index = 2) (hAcomm : IsMulCommutative ↥A) :
    A = (subgroupM k m n).subgroupOf (groupG k m n) := by
  by_contra hne
  have hle := nilpotencyClass_le_two_of_ne_of_index_eq_two_of_isMulCommutative hAidx
    (index_subgroupM_subgroupOf_groupG k m n) hAcomm
    (isMulCommutative_subgroupM_subgroupOf_groupG k m n) hne
  rw [nilpotencyClass_groupG hk] at hle
  omega

/-- Uniqueness of the index-$2$ abelian subgroup of $H$: every index-$2$ abelian subgroup of $H$
equals $H \cap M$. -/
theorem eq_subgroupM_subgroupOf_groupH {k m n : ℕ} (hk : 3 ≤ k)
    {A : Subgroup ↥(groupH k m n)} (hAidx : A.index = 2) (hAcomm : IsMulCommutative ↥A) :
    A = (subgroupM k m n).subgroupOf (groupH k m n) := by
  by_contra hne
  have hle := nilpotencyClass_le_two_of_ne_of_index_eq_two_of_isMulCommutative hAidx
    (index_subgroupM_subgroupOf_groupH k m n) hAcomm
    (isMulCommutative_subgroupM_subgroupOf_groupH k m n) hne
  rw [nilpotencyClass_groupH hk] at hle
  omega

/-- The groups $G$ and $H$ are not isomorphic for $n > m \ge k \ge 3$. -/
theorem isEmpty_mulEquiv_groupG_groupH {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    IsEmpty (↥(groupG k m n) ≃* ↥(groupH k m n)) := by
  refine ⟨fun e ↦ ?_⟩
  let MG := (subgroupM k m n).subgroupOf (groupG k m n)
  let MH := (subgroupM k m n).subgroupOf (groupH k m n)
  let A : Subgroup ↥(groupH k m n) := MG.map e.toMonoidHom
  have hMGidx : MG.index = 2 := index_subgroupM_subgroupOf_groupG k m n
  have hMGnorm : MG.Normal := Subgroup.normal_of_index_eq_two hMGidx
  have hAnorm : A.Normal := ⟨fun n hn y ↦ by
    obtain ⟨g, rfl⟩ := e.surjective y
    obtain ⟨m, hm, rfl⟩ := hn
    exact ⟨g * m * g⁻¹, hMGnorm.conj_mem m hm g, by simp⟩⟩
  have hAidx : A.index = 2 := by
    let eQ : ↥(groupG k m n) ⧸ MG ≃* ↥(groupH k m n) ⧸ A :=
      QuotientGroup.congr MG A e rfl
    rw [Subgroup.index_eq_card, ← Nat.card_congr eQ.toEquiv, ← Subgroup.index_eq_card, hMGidx]
  have hMGcomm := isMulCommutative_subgroupM_subgroupOf_groupG k m n
  have hAcomm : IsMulCommutative ↥A := by
    let eA : ↥MG ≃* ↥A := Subgroup.equivMapOfInjective MG e.toMonoidHom e.injective
    exact ⟨⟨fun a b ↦ eA.symm.injective (by
      rw [map_mul, map_mul]; exact hMGcomm.is_comm.comm (eA.symm a) (eA.symm b))⟩⟩
  have hAMH : A = MH := eq_subgroupM_subgroupOf_groupH hk hAidx hAcomm
  let eM : ↥MG ≃* ↥MH :=
    (Subgroup.equivMapOfInjective MG e.toMonoidHom e.injective).trans (MulEquiv.subgroupCongr hAMH)
  have hexp := Monoid.exponent_eq_of_mulEquiv eM
  rw [exponent_subgroupM_subgroupOf_groupG hk hmk hnm,
    exponent_subgroupM_subgroupOf_groupH hk hmk hnm] at hexp
  have hinj := Nat.pow_right_injective (by decide : 1 < 2) hexp
  omega

end StructureInvariants

end Papers.arxiv_2406_01810

end
