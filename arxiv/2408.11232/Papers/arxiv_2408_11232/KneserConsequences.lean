module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v2),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.Additive.MaximalSumFree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Consequences of Kneser's Theorem in Prime Vector Spaces

This file formalizes the additive-combinatorial preliminaries in $\mathbb{F}_p^\ell$ derived from
Kneser's theorem and the Cauchy--Davenport theorem in Section 2 of Reiher and Zotova, *Large
sum-free sets in finite vector spaces I* (`arXiv:2408.11232v2`):

1. **Disjoint-sumset triple bound and codimension-one stability**:
   For nonempty subsets $A, B, C$ of a finite $\mathbb{F}_p$-vector space $V$ of dimension
   $\ell \ge 1$ with $(A + B) \cap C = \varnothing$, Kneser's theorem applied to the stabilizer
   subspace $K = \mathrm{Sym}(A + B)$ yields $|A| + |B| + |C| \le (p + 1) p^{\ell - 1}$. Moreover,
   whenever $|A| + |B| + |C| > (p^2 + 1) p^{\ell - 2}$ (valid for all $\ell \ge 1$, equivalently
   $p (|A| + |B| + |C|) > (p^2 + 1) p^{\ell - 1}$), $V$ splits as $K \oplus L$ with $\dim L = 1$
   and projections $A_\star, B_\star, C_\star \subseteq L$ satisfying $X \subseteq K + X_\star$,
   $|A_\star| + |B_\star| + |C_\star| = p + 1$, and $L = (C_\star - A_\star) \mathbin{\dot{\cup}}
   B_\star$. On $\mathbb{F}_p^\ell$, transporting $K \oplus L$ via a linear automorphism normalizes
   $A, B, C$ into fibers over subsets $A_0, B_0, C_0 \subseteq \mathbb{F}_p$ of the first
   coordinate.
2. **Difference-set covering and density bound**:
   For an odd prime $p$ and $\ell \ge 1$, if nonempty subsets $A, B, C \subseteq \mathbb{F}_p^\ell$
   satisfy $(A + B) \cap C = \varnothing$, $|A| + |B| + |C| > (p^2 + 1) p^{\ell - 2}$, and
   $|A - C| < |B| + p^{\ell - 1}$, then $B - B = \mathbb{F}_p^\ell$ and
   $|A| + |C| \le \frac{1}{2}(p + 1) p^{\ell - 1}$.

Note that the sumset pigeonhole lemma (`\label{Bdumm}`, $|A| + |B| > |G| \implies A + B = G$) is
already available in `PaperLib.Combinatorics.Additive.MaximalSumFree` as
`Set.add_eq_univ_of_ncard_add_ncard_gt`.

## Main declarations

* `Set.ncard_add_ncard_add_ncard_le_mul_pow_finrank_sub_one_of_disjoint_add` and
  `Set.ncard_add_ncard_add_ncard_le_of_disjoint_add`: upper bound
  $|A| + |B| + |C| \le (p + 1) p^{\ell - 1}$ when $(A + B) \cap C = \varnothing$.
* `Set.exists_isCompl_and_finrank_eq_one_module_of_disjoint_add`,
  `Set.exists_isCompl_and_finrank_eq_one_module_of_lt_mul`,
  `Set.exists_isCompl_and_finrank_eq_one_of_disjoint_add`,
  `Set.exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_lt_mul`, and
  `Set.exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_two_le`: direct-sum decomposition
  $V = K \oplus L$ with $\dim L = 1$ and $L = (C_\star - A_\star) \mathbin{\dot{\cup}} B_\star$
  above the $(p^2 + 1) p^{\ell - 2}$ threshold.
* `Set.exists_linearEquiv_and_subsets_zmod_of_disjoint_add`,
  `Set.exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_lt_mul`, and
  `Set.exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_two_le`: coordinate-normalized form of
  the direct-sum decomposition via a linear automorphism of $\mathbb{F}_p^\ell$.
* `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add`,
  `Set.sub_self_eq_univ_and_two_mul_ncard_add_ncard_le_of_disjoint_add`,
  `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_lt_mul`,
  `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_two_le`, and
  `Set.sub_self_eq_univ_and_ncard_add_ncard_le_module_of_disjoint_add`: difference-set covering
  $B - B = \mathbb{F}_p^\ell$ and $|A| + |C| \le \frac{1}{2}(p + 1) p^{\ell - 1}$ for odd primes.
* `Set.exists_sharp_triple_fin_two_zmod_three`: concrete witness in $\mathbb{F}_3^2$ verifying
  joint non-vacuity and simultaneous sharpness of both upper bounds.

## Source correspondence

Formalizes Section 2 (`\label{sec:prelim}`, lines 515--669) of Christian Reiher and Sofia Zotova,
*Large sum-free sets in finite vector spaces I*, `arXiv:2408.11232v2`:

* `\label{Bdumm}` (Lemma 2.4): proved in `PaperLib.Combinatorics.Additive.MaximalSumFree` as
  `Set.add_eq_univ_of_ncard_add_ncard_gt`.
* `\label{lem:42}` (Lemma 2.5, including `\label{it:42i}`,
  and `\label{eq:1751}`):
  `Set.ncard_add_ncard_add_ncard_le_mul_pow_finrank_sub_one_of_disjoint_add`,
  `Set.ncard_add_ncard_add_ncard_le_of_disjoint_add`,
  `Set.exists_isCompl_and_finrank_eq_one_module_of_disjoint_add`,
  `Set.exists_isCompl_and_finrank_eq_one_module_of_lt_mul`,
  `Set.exists_isCompl_and_finrank_eq_one_of_disjoint_add`,
  `Set.exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_lt_mul`,
  `Set.exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_two_le`,
  `Set.exists_linearEquiv_and_subsets_zmod_of_disjoint_add`,
  `Set.exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_lt_mul`,
  `Set.exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_two_le`.
* `\label{lem:ABCD}` (Lemma 2.6, including `\label{eq:A-C}` and `\label{eq:B-B}`):
  `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add`,
  `Set.sub_self_eq_univ_and_two_mul_ncard_add_ncard_le_of_disjoint_add`,
  `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_lt_mul`,
  `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_two_le`,
  `Set.sub_self_eq_univ_and_ncard_add_ncard_le_module_of_disjoint_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_11232

open Set
open scoped Finset Pointwise

namespace Set

/-! ### Threshold equivalences and linear-algebraic helpers -/

private lemma zpow_bound_iff_lt_mul {p ℓ m : ℕ} (hp : 0 < p) (hℓ : 1 ≤ ℓ) :
    (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (m : ℝ) ↔
      (p ^ 2 + 1) * p ^ (ℓ - 1) < p * m := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ) ≠ 0 := hp_real.ne'
  have hexp : ((ℓ : ℤ) - 2) = (((ℓ - 1 : ℕ) : ℤ) - 1) := by
    rw [Nat.cast_sub hℓ]
    ring
  rw [← mul_lt_mul_iff_right₀ hp_real, hexp, zpow_sub_one₀ hp_ne, zpow_natCast]
  have hcancel : (p : ℝ) * ((p ^ 2 + 1 : ℝ) * ((p : ℝ) ^ (ℓ - 1) * (p : ℝ)⁻¹)) =
      ((p ^ 2 + 1) * p ^ (ℓ - 1) : ℕ) := by
    push_cast
    field_simp
  rw [hcancel]
  exact_mod_cast Iff.rfl

private lemma lt_mul_of_two_le_bound {p ℓ m : ℕ} (hp : 0 < p) (hℓ : 2 ≤ ℓ)
    (h : (p ^ 2 + 1) * p ^ (ℓ - 2) < m) :
    (p ^ 2 + 1) * p ^ (ℓ - 1) < p * m := by
  have hexp : ℓ - 1 = (ℓ - 2) + 1 := by omega
  calc (p ^ 2 + 1) * p ^ (ℓ - 1)
      = p * ((p ^ 2 + 1) * p ^ (ℓ - 2)) := by rw [hexp, pow_succ]; ring
    _ < p * m := (Nat.mul_lt_mul_left hp).mpr h

private lemma nontrivial_of_nonempty_disjoint_add {G : Type*} [Add G] {A B C : Set G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C) :
    Nontrivial G := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  exact ⟨⟨a + b, c, fun heq ↦ disjoint_left.mp hdisj (add_mem_add ha hb) (heq ▸ hc)⟩⟩

private lemma finrank_fin_fun_zmod {p ℓ : ℕ} (hp : p.Prime) :
    Module.finrank (ZMod p) (Fin ℓ → ZMod p) = ℓ := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp

private lemma ncard_neg_eq {G : Type*} [InvolutiveNeg G] (S : Set G) :
    (-S).ncard = S.ncard := by
  have heq : -S = Neg.neg '' S := by ext x; simp
  rw [heq, ncard_image_of_injective S neg_injective]

private lemma kneser_stabilizer_submodule_bound {p : ℕ} (hp : p.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] [DecidableEq V]
    {Af Bf Cf : Finset V} (hAf : Af.Nonempty) (hBf : Bf.Nonempty) (hCf : Cf.Nonempty)
    (hdisj : Disjoint (Af + Bf) Cf) :
    let K : Submodule (ZMod p) V :=
      AddSubgroup.toZModSubmodule p (AddAction.stabilizer V (Af + Bf))
    let Kf : Finset V := (Af + Bf).addStabilizer
    (∀ x, x ∈ Kf ↔ x ∈ K) ∧
      #Kf = p ^ Module.finrank (ZMod p) K ∧
      Module.finrank (ZMod p) K ≤ Module.finrank (ZMod p) V - 1 ∧
      #(Af + Kf) + #(Bf + Kf) + #(Cf + Kf) ≤ p ^ Module.finrank (ZMod p) V + #Kf := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype V := Fintype.ofFinite V
  have hAB : (Af + Bf).Nonempty := hAf.add hBf
  set K_add : AddSubgroup V := AddAction.stabilizer V (Af + Bf)
  set K : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p K_add
  set Kf : Finset V := (Af + Bf).addStabilizer
  have hmem : ∀ x, x ∈ Kf ↔ x ∈ K := fun x ↦
    (Finset.mem_addStabilizer_iff_mem_stabilizer hAB).trans Iff.rfl
  have hcard_K : #Kf = p ^ Module.finrank (ZMod p) K := by
    rw [Finset.card_addStabilizer_eq_natCard hAB]
    change Nat.card K = p ^ Module.finrank (ZMod p) K
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := K), Nat.card_zmod]
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    obtain ⟨a₀, ha₀⟩ := hAf
    obtain ⟨b₀, hb₀⟩ := hBf
    obtain ⟨c₀, hc₀⟩ := hCf
    have hmem_top : c₀ - (a₀ + b₀) ∈ K := htop ▸ Submodule.mem_top
    have hk : c₀ - (a₀ + b₀) ∈ Kf := (hmem _).mpr hmem_top
    have hc_in : c₀ ∈ (Af + Bf) + Kf :=
      Finset.mem_add.mpr ⟨a₀ + b₀, Finset.add_mem_add ha₀ hb₀, c₀ - (a₀ + b₀), hk,
        add_sub_cancel (a₀ + b₀) c₀⟩
    rw [Finset.add_addStabilizer_eq_self hAB] at hc_in
    exact Finset.disjoint_left.mp hdisj hc_in hc₀
  have hfinrank_lt : Module.finrank (ZMod p) K < Module.finrank (ZMod p) V :=
    Submodule.finrank_lt hK_ne_top
  have hfinrank_le : Module.finrank (ZMod p) K ≤ Module.finrank (ZMod p) V - 1 := by omega
  have hdisj_CK : Disjoint (Af + Bf) (Cf + Kf) := by
    refine Finset.disjoint_left.mpr fun z hzAB hzCK ↦ ?_
    obtain ⟨c, hcC, k, hkK, rfl⟩ := Finset.mem_add.mp hzCK
    have hk_neg : -k ∈ Kf := Finset.neg_mem_addStabilizer hAB hkK
    have hc_in : c ∈ (Af + Bf) + Kf :=
      Finset.mem_add.mpr ⟨c + k, hzAB, -k, hk_neg, add_neg_cancel_right c k⟩
    rw [Finset.add_addStabilizer_eq_self hAB] at hc_in
    exact Finset.disjoint_left.mp hdisj hc_in hcC
  have hcard_V : Fintype.card V = p ^ Module.finrank (ZMod p) V := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card]
  have hAB_CK : #(Af + Bf) + #(Cf + Kf) ≤ p ^ Module.finrank (ZMod p) V := by
    rw [← Finset.card_union_of_disjoint hdisj_CK, ← hcard_V]
    exact Finset.card_le_univ _
  have hkneser : #(Af + Kf) + #(Bf + Kf) ≤ #(Af + Bf) + #Kf :=
    Finset.card_add_stabilizer_add_le hAf hBf
  exact ⟨hmem, hcard_K, hfinrank_le, by omega⟩

private lemma card_add_submodule_eq_ncard_proj_mul {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] [DecidableEq V] {K L : Submodule R V} (hKL : IsCompl K L)
    {Kf : Finset V} (hKf : ∀ x, x ∈ Kf ↔ x ∈ K) (Xf : Finset V) :
    let proj := L.projection K hKL.symm
    #(Xf + Kf) = ((proj '' (Xf : Set V)).ncard) * #Kf := by
  set proj := L.projection K hKL.symm
  set Xf_star : Finset V := Xf.image proj
  have hsub_K : ∀ x : V, x - proj x ∈ K := fun x ↦ by
    rw [← Submodule.projection_apply_eq_zero_iff hKL.symm, map_sub,
      Submodule.projection_apply_of_mem_left hKL.symm (Submodule.projection_apply_mem hKL.symm x),
      sub_self]
  have hsum_eq : Xf + Kf = Xf_star + Kf := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Xf_star]
    constructor
    · rintro ⟨x, hx, k, hk, rfl⟩
      refine ⟨proj x, ⟨x, hx, rfl⟩, (x - proj x) + k, ?_, by abel⟩
      exact (hKf _).mpr (K.add_mem (hsub_K x) ((hKf k).mp hk))
    · rintro ⟨_, ⟨x, hx, rfl⟩, k, hk, rfl⟩
      refine ⟨x, hx, k - (x - proj x), ?_, by abel⟩
      exact (hKf _).mpr (K.sub_mem ((hKf k).mp hk) (hsub_K x))
  have hbij : Xf_star + Kf = (Xf_star ×ˢ Kf).image (fun p ↦ p.1 + p.2) := by
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩,
      fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩⟩
  have hinj : Set.InjOn (fun p : V × V ↦ p.1 + p.2) ↑(Xf_star ×ˢ Kf) := by
    rintro ⟨y₁, k₁⟩ h₁ ⟨y₂, k₂⟩ h₂ heq
    obtain ⟨hx₁, hk₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨hx₂, hk₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hx₂
    have hy₁ : proj x₁ ∈ L := Submodule.projection_apply_mem hKL.symm x₁
    have hy₂ : proj x₂ ∈ L := Submodule.projection_apply_mem hKL.symm x₂
    have hk₁0 : proj k₁ = 0 :=
      (Submodule.projection_apply_eq_zero_iff hKL.symm).mpr ((hKf k₁).mp hk₁)
    have hk₂0 : proj k₂ = 0 :=
      (Submodule.projection_apply_eq_zero_iff hKL.symm).mpr ((hKf k₂).mp hk₂)
    have hp_eq : proj (proj x₁ + k₁) = proj (proj x₂ + k₂) := congrArg proj heq
    rw [map_add, map_add, Submodule.projection_apply_of_mem_left hKL.symm hy₁,
      Submodule.projection_apply_of_mem_left hKL.symm hy₂, hk₁0, hk₂0, add_zero, add_zero] at hp_eq
    have hk_eq : k₁ = k₂ := add_left_cancel (hp_eq ▸ heq)
    exact Prod.ext hp_eq hk_eq
  rw [hsum_eq, hbij, Finset.card_image_of_injOn hinj, Finset.card_product]
  have hcoe : (Xf_star : Set V) = proj '' (Xf : Set V) := Finset.coe_image
  rw [← ncard_coe_finset Xf_star, hcoe]

/-! ### Disjoint-sumset triple bound and codimension-one stability in `ZMod p`-modules -/

private lemma ncard_triple_le_of_finrank_pos {p : ℕ} (hp : p.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hℓ : 1 ≤ Module.finrank (ZMod p) V)
    {A B C : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdisj : Disjoint (A + B) C) :
    A.ncard + B.ncard + C.ncard ≤ (p + 1) * p ^ (Module.finrank (ZMod p) V - 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype V := Fintype.ofFinite V
  have hAf : A.toFinset.Nonempty := toFinset_nonempty.mpr hA
  have hBf : B.toFinset.Nonempty := toFinset_nonempty.mpr hB
  have hCf : C.toFinset.Nonempty := toFinset_nonempty.mpr hC
  have hdisj_f : Disjoint (A.toFinset + B.toFinset) C.toFinset := by
    rw [← Finset.disjoint_coe, Finset.coe_add, coe_toFinset, coe_toFinset, coe_toFinset]
    exact hdisj
  obtain ⟨_, hcard_K, hfinrank_le, hbound⟩ :=
    kneser_stabilizer_submodule_bound hp hAf hBf hCf hdisj_f
  set Kf := (A.toFinset + B.toFinset).addStabilizer
  have h0K : (0 : V) ∈ Kf := Finset.zero_mem_addStabilizer (hAf.add hBf)
  have hA_le : #A.toFinset ≤ #(A.toFinset + Kf) :=
    Finset.card_le_card fun x hx ↦ Finset.mem_add.mpr ⟨x, hx, 0, h0K, add_zero x⟩
  have hB_le : #B.toFinset ≤ #(B.toFinset + Kf) :=
    Finset.card_le_card fun x hx ↦ Finset.mem_add.mpr ⟨x, hx, 0, h0K, add_zero x⟩
  have hC_le : #C.toFinset ≤ #(C.toFinset + Kf) :=
    Finset.card_le_card fun x hx ↦ Finset.mem_add.mpr ⟨x, hx, 0, h0K, add_zero x⟩
  have hKf_le : #Kf ≤ p ^ (Module.finrank (ZMod p) V - 1) :=
    hcard_K ▸ Nat.pow_le_pow_right hp.pos hfinrank_le
  have hpow : p ^ Module.finrank (ZMod p) V = p * p ^ (Module.finrank (ZMod p) V - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
  rw [ncard_eq_toFinset_card' A, ncard_eq_toFinset_card' B, ncard_eq_toFinset_card' C]
  calc #A.toFinset + #B.toFinset + #C.toFinset
      ≤ #(A.toFinset + Kf) + #(B.toFinset + Kf) + #(C.toFinset + Kf) := by omega
    _ ≤ p ^ Module.finrank (ZMod p) V + #Kf := hbound
    _ ≤ p * p ^ (Module.finrank (ZMod p) V - 1) + p ^ (Module.finrank (ZMod p) V - 1) := by
        rw [hpow]; omega
    _ = (p + 1) * p ^ (Module.finrank (ZMod p) V - 1) := by ring

/-- For a prime `p` and three nonempty subsets `A, B, C` of a finite `ZMod p`-vector space `V`
with `Disjoint (A + B) C`,
`A.ncard + B.ncard + C.ncard ≤ (p + 1) * p ^ (Module.finrank (ZMod p) V - 1)`. -/
theorem ncard_add_ncard_add_ncard_le_mul_pow_finrank_sub_one_of_disjoint_add
    {p : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {A B C : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdisj : Disjoint (A + B) C) :
    A.ncard + B.ncard + C.ncard ≤ (p + 1) * p ^ (Module.finrank (ZMod p) V - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Nontrivial V := nontrivial_of_nonempty_disjoint_add hA hB hC hdisj
  exact ncard_triple_le_of_finrank_pos hp Module.finrank_pos hA hB hC hdisj

private lemma line_eq_sub_union_of_cauchy_davenport {p : ℕ} (hp : p.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {K L : Submodule (ZMod p) V} (hKL : IsCompl K L) (hfinrank_L : Module.finrank (ZMod p) L = 1)
    {A_star B_star C_star : Set V}
    (hA_ne : A_star.Nonempty) (hB_ne : B_star.Nonempty) (hC_ne : C_star.Nonempty)
    (hA_sub : A_star ⊆ (L : Set V)) (hB_sub : B_star ⊆ (L : Set V))
    (hC_sub : C_star ⊆ (L : Set V))
    (hsum_eq : A_star.ncard + B_star.ncard + C_star.ncard = p + 1)
    (hdisj_star : Disjoint (C_star - A_star) B_star) :
    (L : Set V) = (C_star - A_star) ∪ B_star := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hCA_sub : C_star - A_star ⊆ (L : Set V) := by
    rintro z hz
    obtain ⟨c, hc, a, ha, rfl⟩ := mem_sub.mp hz
    exact L.sub_mem (hC_sub hc) (hA_sub ha)
  have hunion_sub : (C_star - A_star) ∪ B_star ⊆ (L : Set V) := union_subset hCA_sub hB_sub
  let eL : L ≃ₗ[ZMod p] ZMod p :=
    LinearEquiv.ofFinrankEq L (ZMod p) (by rw [hfinrank_L, Module.finrank_self])
  let φ : V →ₗ[ZMod p] ZMod p := eL.toLinearMap.comp (L.projectionOnto K hKL.symm)
  have hinj_L : Set.InjOn φ (L : Set V) := by
    intro x hx y hy hxy
    have heq := eL.injective hxy
    have hval := congrArg Subtype.val heq
    simpa only [Submodule.coe_projectionOnto_apply,
      Submodule.projection_apply_of_mem_left hKL.symm hx,
      Submodule.projection_apply_of_mem_left hKL.symm hy] using hval
  set As : Finset (ZMod p) := (φ '' A_star).toFinset
  set Bs : Finset (ZMod p) := (φ '' B_star).toFinset
  set Cs : Finset (ZMod p) := (φ '' C_star).toFinset
  have hAs_card : #As = A_star.ncard := by
    rw [← ncard_coe_finset As, coe_toFinset, (hinj_L.mono hA_sub).ncard_image]
  have hBs_card : #Bs = B_star.ncard := by
    rw [← ncard_coe_finset Bs, coe_toFinset, (hinj_L.mono hB_sub).ncard_image]
  have hCs_card : #Cs = C_star.ncard := by
    rw [← ncard_coe_finset Cs, coe_toFinset, (hinj_L.mono hC_sub).ncard_image]
  have hCA_coe : ((Cs - As : Finset (ZMod p)) : Set (ZMod p)) = φ '' (C_star - A_star) := by
    rw [Finset.coe_sub, coe_toFinset, coe_toFinset]
    ext z
    simp only [mem_sub, mem_image]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨c - a, sub_mem_sub hc ha, map_sub φ c a⟩
    · rintro ⟨_, ⟨c, hc, a, ha, rfl⟩, rfl⟩
      exact ⟨φ c, ⟨c, hc, rfl⟩, φ a, ⟨a, ha, rfl⟩, (map_sub φ c a).symm⟩
  have hCA_card : #(Cs - As) = (C_star - A_star).ncard := by
    rw [← ncard_coe_finset (Cs - As), hCA_coe, (hinj_L.mono hCA_sub).ncard_image]
  have hAs_ne : As.Nonempty := toFinset_nonempty.mpr (hA_ne.image φ)
  have hBs_ne : Bs.Nonempty := toFinset_nonempty.mpr (hB_ne.image φ)
  have hCs_ne : Cs.Nonempty := toFinset_nonempty.mpr (hC_ne.image φ)
  have hcd := ZMod.cauchy_davenport hp hCs_ne hAs_ne.neg
  rw [Finset.card_neg, ← sub_eq_add_neg] at hcd
  have hBs_pos : 1 ≤ #Bs := hBs_ne.card_pos
  have hAs_pos : 1 ≤ #As := hAs_ne.card_pos
  have hCs_pos : 1 ≤ #Cs := hCs_ne.card_pos
  have hp_le : p ≤ (C_star - A_star).ncard + B_star.ncard := by
    rw [← hCA_card, ← hBs_card]
    have hsum_f : #As + #Bs + #Cs = p + 1 := by omega
    have hmin : min p (#Cs + #As - 1) = p - #Bs := by omega
    rw [hmin] at hcd
    omega
  have hunion_card : p ≤ ((C_star - A_star) ∪ B_star).ncard := by
    rwa [ncard_union_eq hdisj_star]
  have hL_card : (L : Set V).ncard = p := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card L = p
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), Nat.card_zmod, hfinrank_L, pow_one]
  exact (eq_of_subset_of_ncard_le hunion_sub (hL_card.symm ▸ hunion_card)).symm

private lemma exists_isCompl_of_finrank_pos {p : ℕ} (hp : p.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hℓ : 1 ≤ Module.finrank (ZMod p) V)
    {A B C : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1) * p ^ (Module.finrank (ZMod p) V - 1) <
      p * (A.ncard + B.ncard + C.ncard)) :
    ∃ (K L : Submodule (ZMod p) V) (A_star B_star C_star : Set V),
      IsCompl K L ∧
      Module.finrank (ZMod p) L = 1 ∧
      A_star ⊆ (L : Set V) ∧ B_star ⊆ (L : Set V) ∧ C_star ⊆ (L : Set V) ∧
      A ⊆ (K : Set V) + A_star ∧ B ⊆ (K : Set V) + B_star ∧ C ⊆ (K : Set V) + C_star ∧
      A_star.ncard + B_star.ncard + C_star.ncard = p + 1 ∧
      Disjoint (C_star - A_star) B_star ∧
      (L : Set V) = (C_star - A_star) ∪ B_star := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype V := Fintype.ofFinite V
  set ℓ := Module.finrank (ZMod p) V
  set Af := A.toFinset
  set Bf := B.toFinset
  set Cf := C.toFinset
  have hAf : Af.Nonempty := toFinset_nonempty.mpr hA
  have hBf : Bf.Nonempty := toFinset_nonempty.mpr hB
  have hCf : Cf.Nonempty := toFinset_nonempty.mpr hC
  have hdisj_f : Disjoint (Af + Bf) Cf := by
    rw [← Finset.disjoint_coe, Finset.coe_add, coe_toFinset, coe_toFinset, coe_toFinset]
    exact hdisj
  obtain ⟨hmem_K, hcard_K, hfinrank_le, hbound⟩ :=
    kneser_stabilizer_submodule_bound hp hAf hBf hCf hdisj_f
  set K : Submodule (ZMod p) V :=
    AddSubgroup.toZModSubmodule p (AddAction.stabilizer V (Af + Bf))
  set Kf : Finset V := (Af + Bf).addStabilizer
  have h0K : (0 : V) ∈ Kf := Finset.zero_mem_addStabilizer (hAf.add hBf)
  have hA_le : #Af ≤ #(Af + Kf) :=
    Finset.card_le_card fun x hx ↦ Finset.mem_add.mpr ⟨x, hx, 0, h0K, add_zero x⟩
  have hB_le : #Bf ≤ #(Bf + Kf) :=
    Finset.card_le_card fun x hx ↦ Finset.mem_add.mpr ⟨x, hx, 0, h0K, add_zero x⟩
  have hC_le : #Cf ≤ #(Cf + Kf) :=
    Finset.card_le_card fun x hx ↦ Finset.mem_add.mpr ⟨x, hx, 0, h0K, add_zero x⟩
  have hpow : p ^ ℓ = p * p ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
  have hS_eq : A.ncard + B.ncard + C.ncard = #Af + #Bf + #Cf := by
    rw [ncard_eq_toFinset_card' A, ncard_eq_toFinset_card' B, ncard_eq_toFinset_card' C]
  have hpKf_gt : p ^ (ℓ - 1) < p * #Kf := by
    have hbound' : #(Af + Kf) + #(Bf + Kf) + #(Cf + Kf) ≤ p ^ ℓ + #Kf := hbound
    have h1 : #Af + #Bf + #Cf ≤ p * p ^ (ℓ - 1) + #Kf := by omega
    have h2 : (p ^ 2 + 1) * p ^ (ℓ - 1) < p * (p * p ^ (ℓ - 1) + #Kf) := by
      calc (p ^ 2 + 1) * p ^ (ℓ - 1) < p * (#Af + #Bf + #Cf) := by rwa [← hS_eq]
        _ ≤ p * (p * p ^ (ℓ - 1) + #Kf) := Nat.mul_le_mul_left p h1
    have h3 : (p ^ 2 + 1) * p ^ (ℓ - 1) = p * (p * p ^ (ℓ - 1)) + p ^ (ℓ - 1) := by ring
    have h4 : p * (p * p ^ (ℓ - 1) + #Kf) = p * (p * p ^ (ℓ - 1)) + p * #Kf := by ring
    omega
  have hfinrank_K : Module.finrank (ZMod p) K = ℓ - 1 := by
    by_contra hne
    have hk1 : Module.finrank (ZMod p) K + 1 ≤ ℓ - 1 := by omega
    have hle : p * #Kf ≤ p ^ (ℓ - 1) := by
      rw [hcard_K, ← pow_succ']
      exact Nat.pow_le_pow_right hp.pos hk1
    omega
  have hKf_card : #Kf = p ^ (ℓ - 1) := by rw [hcard_K, hfinrank_K]
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  have hfinrank_L : Module.finrank (ZMod p) L = 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K L
    rw [hKL.sup_eq_top, hKL.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      hfinrank_K] at hsum
    omega
  set proj := L.projection K hKL.symm
  set A_star : Set V := proj '' A
  set B_star : Set V := proj '' B
  set C_star : Set V := proj '' C
  have hsub_K : ∀ x : V, x - proj x ∈ K := fun x ↦ by
    rw [← Submodule.projection_apply_eq_zero_iff hKL.symm, map_sub,
      Submodule.projection_apply_of_mem_left hKL.symm (Submodule.projection_apply_mem hKL.symm x),
      sub_self]
  have hsub_L : ∀ X : Set V, proj '' X ⊆ (L : Set V) := by
    rintro X _ ⟨x, _, rfl⟩
    exact Submodule.projection_apply_mem hKL.symm x
  have hcov : ∀ X : Set V, X ⊆ (K : Set V) + proj '' X := fun X x hx ↦
    ⟨x - proj x, hsub_K x, proj x, mem_image_of_mem proj hx, sub_add_cancel x (proj x)⟩
  have hAK : #(Af + Kf) = A_star.ncard * p ^ (ℓ - 1) := by
    have h := card_add_submodule_eq_ncard_proj_mul hKL hmem_K Af
    dsimp only at h
    rw [h, hKf_card]
    dsimp only [Af, proj, A_star]
    rw [coe_toFinset]
  have hBK : #(Bf + Kf) = B_star.ncard * p ^ (ℓ - 1) := by
    have h := card_add_submodule_eq_ncard_proj_mul hKL hmem_K Bf
    dsimp only at h
    rw [h, hKf_card]
    dsimp only [Bf, proj, B_star]
    rw [coe_toFinset]
  have hCK : #(Cf + Kf) = C_star.ncard * p ^ (ℓ - 1) := by
    have h := card_add_submodule_eq_ncard_proj_mul hKL hmem_K Cf
    dsimp only at h
    rw [h, hKf_card]
    dsimp only [Cf, proj, C_star]
    rw [coe_toFinset]
  have hpow_pos : 0 < p ^ (ℓ - 1) := pow_pos hp.pos _
  have hsum_le : A_star.ncard + B_star.ncard + C_star.ncard ≤ p + 1 := by
    have hmul : (A_star.ncard + B_star.ncard + C_star.ncard) * p ^ (ℓ - 1) ≤
        (p + 1) * p ^ (ℓ - 1) := by
      calc (A_star.ncard + B_star.ncard + C_star.ncard) * p ^ (ℓ - 1)
          = #(Af + Kf) + #(Bf + Kf) + #(Cf + Kf) := by rw [hAK, hBK, hCK]; ring
        _ ≤ p ^ ℓ + #Kf := hbound
        _ = (p + 1) * p ^ (ℓ - 1) := by rw [hpow, hKf_card]; ring
    exact Nat.le_of_mul_le_mul_right hmul hpow_pos
  have hsum_gt : p < A_star.ncard + B_star.ncard + C_star.ncard := by
    have hS_gt : p * p ^ (ℓ - 1) < #Af + #Bf + #Cf := by
      have h1 : p * (p * p ^ (ℓ - 1)) < p * (#Af + #Bf + #Cf) := by
        calc p * (p * p ^ (ℓ - 1)) < (p ^ 2 + 1) * p ^ (ℓ - 1) := by
              have : (p ^ 2 + 1) * p ^ (ℓ - 1) = p * (p * p ^ (ℓ - 1)) + p ^ (ℓ - 1) := by ring
              omega
          _ < p * (#Af + #Bf + #Cf) := by rwa [← hS_eq]
      exact (Nat.mul_lt_mul_left hp.pos).mp h1
    have hmul : p * p ^ (ℓ - 1) <
        (A_star.ncard + B_star.ncard + C_star.ncard) * p ^ (ℓ - 1) := by
      calc p * p ^ (ℓ - 1) < #Af + #Bf + #Cf := hS_gt
        _ ≤ #(Af + Kf) + #(Bf + Kf) + #(Cf + Kf) := by omega
        _ = (A_star.ncard + B_star.ncard + C_star.ncard) * p ^ (ℓ - 1) := by
            rw [hAK, hBK, hCK]; ring
    exact (Nat.mul_lt_mul_right hpow_pos).mp hmul
  have hsum_eq : A_star.ncard + B_star.ncard + C_star.ncard = p + 1 := by omega
  have hdisj_star : Disjoint (C_star - A_star) B_star := by
    refine disjoint_left.mpr fun y hyCA hyB ↦ ?_
    obtain ⟨_, ⟨c, hc, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩ := mem_sub.mp hyCA
    obtain ⟨b, hb, hpb⟩ := hyB
    have hk_in : (c - proj c) - (a - proj a) - (b - proj b) ∈ Kf :=
      (hmem_K _).mpr (K.sub_mem (K.sub_mem (hsub_K c) (hsub_K a)) (hsub_K b))
    have hc_in : c ∈ (Af + Bf) + Kf := by
      refine Finset.mem_add.mpr ⟨a + b, Finset.add_mem_add (mem_toFinset.mpr ha)
        (mem_toFinset.mpr hb), (c - proj c) - (a - proj a) - (b - proj b), hk_in, ?_⟩
      rw [hpb]
      abel
    rw [Finset.add_addStabilizer_eq_self (hAf.add hBf)] at hc_in
    exact Finset.disjoint_left.mp hdisj_f hc_in (mem_toFinset.mpr hc)
  have hL_eq : (L : Set V) = (C_star - A_star) ∪ B_star :=
    line_eq_sub_union_of_cauchy_davenport hp hKL hfinrank_L (hA.image proj) (hB.image proj)
      (hC.image proj) (hsub_L A) (hsub_L B) (hsub_L C) hsum_eq hdisj_star
  exact ⟨K, L, A_star, B_star, C_star, hKL, hfinrank_L, hsub_L A, hsub_L B, hsub_L C,
    hcov A, hcov B, hcov C, hsum_eq, hdisj_star, hL_eq⟩

/-- Codimension-one Kneser stability in a finite `ZMod p`-vector space `V` (cleared-denominator
`ℕ` form): if `A, B, C ⊆ V` are nonempty with `Disjoint (A + B) C` and
`(p ^ 2 + 1) * p ^ (Module.finrank (ZMod p) V - 1) < p * (A.ncard + B.ncard + C.ncard)`, then
`V = K ⊕ L` for submodules `K, L` with `Module.finrank (ZMod p) L = 1` and subsets
`A_star, B_star, C_star ⊆ L` satisfying `X ⊆ K + X_star`,
`A_star.ncard + B_star.ncard + C_star.ncard = p + 1`, `Disjoint (C_star - A_star) B_star`, and
`(L : Set V) = (C_star - A_star) ∪ B_star`. -/
theorem exists_isCompl_and_finrank_eq_one_module_of_lt_mul
    {p : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {A B C : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1) * p ^ (Module.finrank (ZMod p) V - 1) <
      p * (A.ncard + B.ncard + C.ncard)) :
    ∃ (K L : Submodule (ZMod p) V) (A_star B_star C_star : Set V),
      IsCompl K L ∧
      Module.finrank (ZMod p) L = 1 ∧
      A_star ⊆ (L : Set V) ∧ B_star ⊆ (L : Set V) ∧ C_star ⊆ (L : Set V) ∧
      A ⊆ (K : Set V) + A_star ∧ B ⊆ (K : Set V) + B_star ∧ C ⊆ (K : Set V) + C_star ∧
      A_star.ncard + B_star.ncard + C_star.ncard = p + 1 ∧
      Disjoint (C_star - A_star) B_star ∧
      (L : Set V) = (C_star - A_star) ∪ B_star := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Nontrivial V := nontrivial_of_nonempty_disjoint_add hA hB hC hdisj
  exact exists_isCompl_of_finrank_pos hp Module.finrank_pos hA hB hC hdisj hcard

/-- Codimension-one Kneser stability in a finite `ZMod p`-vector space `V` (exact `ℝ` `zpow` form):
if `A, B, C ⊆ V` are nonempty with `Disjoint (A + B) C` and
`(p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℤ) - 2) <
(A.ncard + B.ncard + C.ncard : ℝ)`, then `V = K ⊕ L` for submodules `K, L` with
`Module.finrank (ZMod p) L = 1` and subsets `A_star, B_star, C_star ⊆ L` satisfying
`X ⊆ K + X_star`, `A_star.ncard + B_star.ncard + C_star.ncard = p + 1`,
`Disjoint (C_star - A_star) B_star`, and `(L : Set V) = (C_star - A_star) ∪ B_star`. -/
theorem exists_isCompl_and_finrank_eq_one_module_of_disjoint_add
    {p : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {A B C : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℤ) - 2) <
      (A.ncard + B.ncard + C.ncard : ℝ)) :
    ∃ (K L : Submodule (ZMod p) V) (A_star B_star C_star : Set V),
      IsCompl K L ∧
      Module.finrank (ZMod p) L = 1 ∧
      A_star ⊆ (L : Set V) ∧ B_star ⊆ (L : Set V) ∧ C_star ⊆ (L : Set V) ∧
      A ⊆ (K : Set V) + A_star ∧ B ⊆ (K : Set V) + B_star ∧ C ⊆ (K : Set V) + C_star ∧
      A_star.ncard + B_star.ncard + C_star.ncard = p + 1 ∧
      Disjoint (C_star - A_star) B_star ∧
      (L : Set V) = (C_star - A_star) ∪ B_star := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Nontrivial V := nontrivial_of_nonempty_disjoint_add hA hB hC hdisj
  have hℓ : 1 ≤ Module.finrank (ZMod p) V := Module.finrank_pos
  have hcard' : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℤ) - 2) <
      ((A.ncard + B.ncard + C.ncard : ℕ) : ℝ) := by push_cast; exact hcard
  exact exists_isCompl_of_finrank_pos hp hℓ hA hB hC hdisj
    ((zpow_bound_iff_lt_mul hp.pos hℓ).mp hcard')

/-! ### Specializations and coordinate normalization on `Fin ℓ → ZMod p` -/

/-- For a prime `p`, `1 ≤ ℓ`, and three nonempty subsets `A, B, C` of `Fin ℓ → ZMod p` with
`Disjoint (A + B) C`, `A.ncard + B.ncard + C.ncard ≤ (p + 1) * p ^ (ℓ - 1)`. -/
theorem ncard_add_ncard_add_ncard_le_of_disjoint_add
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C) :
    A.ncard + B.ncard + C.ncard ≤ (p + 1) * p ^ (ℓ - 1) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hfin : Module.finrank (ZMod p) (Fin ℓ → ZMod p) = ℓ := finrank_fin_fun_zmod hp
  have h := ncard_triple_le_of_finrank_pos hp (hfin.symm ▸ hℓ) hA hB hC hdisj
  rwa [hfin] at h

/-- Direct-sum stability on `Fin ℓ → ZMod p` (cleared-denominator `ℕ` form for all `1 ≤ ℓ`): if
`A, B, C ⊆ Fin ℓ → ZMod p` are nonempty with `Disjoint (A + B) C` and
`(p ^ 2 + 1) * p ^ (ℓ - 1) < p * (A.ncard + B.ncard + C.ncard)`, then `Fin ℓ → ZMod p` decomposes
as `K ⊕ L` with `Module.finrank (ZMod p) L = 1` and subsets `A_star, B_star, C_star ⊆ L` satisfying
`X ⊆ K + X_star`, `A_star.ncard + B_star.ncard + C_star.ncard = p + 1`,
`Disjoint (C_star - A_star) B_star`, and `(L : Set (Fin ℓ → ZMod p)) = (C_star - A_star) ∪ B_star`.
-/
theorem exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_lt_mul
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1) * p ^ (ℓ - 1) < p * (A.ncard + B.ncard + C.ncard)) :
    ∃ (K L : Submodule (ZMod p) (Fin ℓ → ZMod p)) (A_star B_star C_star : Set (Fin ℓ → ZMod p)),
      IsCompl K L ∧
      Module.finrank (ZMod p) L = 1 ∧
      A_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      B_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      C_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      A ⊆ (K : Set (Fin ℓ → ZMod p)) + A_star ∧
      B ⊆ (K : Set (Fin ℓ → ZMod p)) + B_star ∧
      C ⊆ (K : Set (Fin ℓ → ZMod p)) + C_star ∧
      A_star.ncard + B_star.ncard + C_star.ncard = p + 1 ∧
      Disjoint (C_star - A_star) B_star ∧
      (L : Set (Fin ℓ → ZMod p)) = (C_star - A_star) ∪ B_star := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hfin : Module.finrank (ZMod p) (Fin ℓ → ZMod p) = ℓ := finrank_fin_fun_zmod hp
  exact exists_isCompl_of_finrank_pos hp (hfin.symm ▸ hℓ) hA hB hC hdisj (hfin.symm ▸ hcard)

/-- Direct-sum stability on `Fin ℓ → ZMod p` (exact `ℝ` `zpow` form for all `1 ≤ ℓ`): if
`A, B, C ⊆ Fin ℓ → ZMod p` are nonempty with `Disjoint (A + B) C` and
`(p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ)`, then
`Fin ℓ → ZMod p` decomposes as `K ⊕ L` with `Module.finrank (ZMod p) L = 1` and subsets
`A_star, B_star, C_star ⊆ L` satisfying `X ⊆ K + X_star`,
`A_star.ncard + B_star.ncard + C_star.ncard = p + 1`, `Disjoint (C_star - A_star) B_star`, and
`(L : Set (Fin ℓ → ZMod p)) = (C_star - A_star) ∪ B_star`. -/
theorem exists_isCompl_and_finrank_eq_one_of_disjoint_add
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ)) :
    ∃ (K L : Submodule (ZMod p) (Fin ℓ → ZMod p)) (A_star B_star C_star : Set (Fin ℓ → ZMod p)),
      IsCompl K L ∧
      Module.finrank (ZMod p) L = 1 ∧
      A_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      B_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      C_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      A ⊆ (K : Set (Fin ℓ → ZMod p)) + A_star ∧
      B ⊆ (K : Set (Fin ℓ → ZMod p)) + B_star ∧
      C ⊆ (K : Set (Fin ℓ → ZMod p)) + C_star ∧
      A_star.ncard + B_star.ncard + C_star.ncard = p + 1 ∧
      Disjoint (C_star - A_star) B_star ∧
      (L : Set (Fin ℓ → ZMod p)) = (C_star - A_star) ∪ B_star := by
  have hcard' : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) <
      ((A.ncard + B.ncard + C.ncard : ℕ) : ℝ) := by push_cast; exact hcard
  exact exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_lt_mul hp hℓ hA hB hC hdisj
    ((zpow_bound_iff_lt_mul hp.pos hℓ).mp hcard')

/-- Direct-sum stability on `Fin ℓ → ZMod p` for `2 ≤ ℓ` (`ℕ` power form): if
`(p ^ 2 + 1) * p ^ (ℓ - 2) < A.ncard + B.ncard + C.ncard` and `Disjoint (A + B) C`, then
`Fin ℓ → ZMod p` decomposes as `K ⊕ L` with `Module.finrank (ZMod p) L = 1` and subsets
`A_star, B_star, C_star ⊆ L` satisfying `X ⊆ K + X_star`,
`A_star.ncard + B_star.ncard + C_star.ncard = p + 1`, `Disjoint (C_star - A_star) B_star`, and
`(L : Set (Fin ℓ → ZMod p)) = (C_star - A_star) ∪ B_star`. -/
theorem exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_two_le
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 2 ≤ ℓ) {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1) * p ^ (ℓ - 2) < A.ncard + B.ncard + C.ncard) :
    ∃ (K L : Submodule (ZMod p) (Fin ℓ → ZMod p)) (A_star B_star C_star : Set (Fin ℓ → ZMod p)),
      IsCompl K L ∧
      Module.finrank (ZMod p) L = 1 ∧
      A_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      B_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      C_star ⊆ (L : Set (Fin ℓ → ZMod p)) ∧
      A ⊆ (K : Set (Fin ℓ → ZMod p)) + A_star ∧
      B ⊆ (K : Set (Fin ℓ → ZMod p)) + B_star ∧
      C ⊆ (K : Set (Fin ℓ → ZMod p)) + C_star ∧
      A_star.ncard + B_star.ncard + C_star.ncard = p + 1 ∧
      Disjoint (C_star - A_star) B_star ∧
      (L : Set (Fin ℓ → ZMod p)) = (C_star - A_star) ∪ B_star :=
  exists_isCompl_and_finrank_eq_one_of_disjoint_add_of_lt_mul hp (by omega) hA hB hC hdisj
    (lt_mul_of_two_le_bound hp.pos hℓ hcard)

private lemma isCompl_ker_proj_span_single {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) :
    let i₀ : Fin ℓ := ⟨0, hℓ⟩
    let K₀ : Submodule (ZMod p) (Fin ℓ → ZMod p) := LinearMap.ker (LinearMap.proj i₀)
    let L₀ : Submodule (ZMod p) (Fin ℓ → ZMod p) := Submodule.span (ZMod p) {Pi.single i₀ 1}
    IsCompl K₀ L₀ ∧
      Module.finrank (ZMod p) L₀ = 1 ∧
      Module.finrank (ZMod p) K₀ = ℓ - 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  set i₀ : Fin ℓ := ⟨0, hℓ⟩
  set e₀ : Fin ℓ → ZMod p := Pi.single i₀ 1
  set K₀ : Submodule (ZMod p) (Fin ℓ → ZMod p) := LinearMap.ker (LinearMap.proj i₀)
  set L₀ : Submodule (ZMod p) (Fin ℓ → ZMod p) := Submodule.span (ZMod p) {e₀}
  have hdisj : Disjoint K₀ L₀ := by
    rw [Submodule.disjoint_def]
    intro x hxK hxL
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    have hc0 : c = 0 := by
      have h0 : (c • e₀) i₀ = 0 := hxK
      simpa [e₀] using h0
    simp [hc0]
  have hcodisj : Codisjoint K₀ L₀ := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hxK : x - x i₀ • e₀ ∈ K₀ := by
      change (x - x i₀ • e₀) i₀ = 0
      simp [e₀]
    have hxL : x i₀ • e₀ ∈ L₀ := Submodule.mem_span_singleton.mpr ⟨x i₀, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hxK hxL
  have hKL₀ : IsCompl K₀ L₀ := ⟨hdisj, hcodisj⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun h i₀
    simp [e₀] at h1
  have hfinL₀ : Module.finrank (ZMod p) L₀ = 1 := finrank_span_singleton he₀_ne
  have hfinK₀ : Module.finrank (ZMod p) K₀ = ℓ - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K₀ L₀
    rw [hKL₀.sup_eq_top, hKL₀.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_fin_fun_zmod hp, hfinL₀] at hsum
    omega
  exact ⟨hKL₀, hfinL₀, hfinK₀⟩

/-- Coordinate-normalized Kneser stability on `Fin ℓ → ZMod p` (cleared-denominator `ℕ` form for
all `1 ≤ ℓ`): if `A, B, C ⊆ Fin ℓ → ZMod p` are nonempty with `Disjoint (A + B) C` and
`(p ^ 2 + 1) * p ^ (ℓ - 1) < p * (A.ncard + B.ncard + C.ncard)`, there exist a linear automorphism
`φ : (Fin ℓ → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p)` and nonempty subsets `A₀, B₀, C₀ ⊆ ZMod p`
confining the first coordinates of `φ '' A`, `φ '' B`, `φ '' C` with
`A₀.ncard + B₀.ncard + C₀.ncard = p + 1`, `Disjoint (C₀ - A₀) B₀`, and
`(C₀ - A₀) ∪ B₀ = Set.univ`. -/
theorem exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_lt_mul
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1) * p ^ (ℓ - 1) < p * (A.ncard + B.ncard + C.ncard)) :
    ∃ (φ : (Fin ℓ → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p)) (A₀ B₀ C₀ : Set (ZMod p)),
      A₀.Nonempty ∧ B₀.Nonempty ∧ C₀.Nonempty ∧
      (∀ x ∈ φ '' A, x ⟨0, hℓ⟩ ∈ A₀) ∧
      (∀ x ∈ φ '' B, x ⟨0, hℓ⟩ ∈ B₀) ∧
      (∀ x ∈ φ '' C, x ⟨0, hℓ⟩ ∈ C₀) ∧
      A₀.ncard + B₀.ncard + C₀.ncard = p + 1 ∧
      Disjoint (C₀ - A₀) B₀ ∧
      (C₀ - A₀) ∪ B₀ = Set.univ := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  set V := Fin ℓ → ZMod p
  set i₀ : Fin ℓ := ⟨0, hℓ⟩
  set e₀ : V := Pi.single i₀ 1
  set K₀ : Submodule (ZMod p) V := LinearMap.ker (LinearMap.proj i₀)
  set L₀ : Submodule (ZMod p) V := Submodule.span (ZMod p) {e₀}
  obtain ⟨hKL₀, hfinL₀, hfinK₀⟩ := isCompl_ker_proj_span_single hp hℓ
  obtain ⟨K, L, A_star, B_star, C_star, hKL, hfinL, hAsL, hBsL, hCsL,
      hcovA, hcovB, hcovC, hsum_star, hdisj_star, hL_eq⟩ :=
    exists_isCompl_and_finrank_eq_one_module_of_lt_mul hp hA hB hC hdisj
      (by rwa [finrank_fin_fun_zmod hp])
  have hfinK : Module.finrank (ZMod p) K = ℓ - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K L
    rw [hKL.sup_eq_top, hKL.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_fin_fun_zmod hp, hfinL] at hsum
    omega
  let eK : K ≃ₗ[ZMod p] K₀ := LinearEquiv.ofFinrankEq K K₀ (hfinK.trans hfinK₀.symm)
  let eL : L ≃ₗ[ZMod p] L₀ := LinearEquiv.ofFinrankEq L L₀ (hfinL.trans hfinL₀.symm)
  let φ : V ≃ₗ[ZMod p] V :=
    (K.prodEquivOfIsCompl L hKL).symm.trans
      ((eK.prodCongr eL).trans (K₀.prodEquivOfIsCompl L₀ hKL₀))
  have hφ_K : ∀ k ∈ K, (φ k) i₀ = 0 := by
    intro k hk
    have happly : φ k = (eK ⟨k, hk⟩ : V) := by
      change K₀.prodEquivOfIsCompl L₀ hKL₀
        ((eK.prodCongr eL) ((K.prodEquivOfIsCompl L hKL).symm (⟨k, hk⟩ : K))) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
      simp
    rw [happly]
    exact (eK ⟨k, hk⟩).2
  have hφ_L : ∀ l ∈ L, φ l ∈ L₀ := by
    intro l hl
    have happly : φ l = (eL ⟨l, hl⟩ : V) := by
      change K₀.prodEquivOfIsCompl L₀ hKL₀
        ((eK.prodCongr eL) ((K.prodEquivOfIsCompl L hKL).symm (⟨l, hl⟩ : L))) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
      simp
    rw [happly]
    exact (eL ⟨l, hl⟩).2
  let ψ : V →ₗ[ZMod p] ZMod p := (LinearMap.proj i₀).comp φ.toLinearMap
  have hinj_L : Set.InjOn ψ (L : Set V) := by
    intro x hx y hy hxy
    obtain ⟨cx, hcx⟩ := Submodule.mem_span_singleton.mp (hφ_L x hx)
    obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.mp (hφ_L y hy)
    have he₀_i₀ : e₀ i₀ = 1 := by
      dsimp only [e₀]
      exact Pi.single_eq_same (M := fun _ ↦ ZMod p) i₀ 1
    have hcx_eq : cx = ψ x := by
      change cx = (φ x) i₀
      rw [← hcx, Pi.smul_apply, he₀_i₀, smul_eq_mul, mul_one]
    have hcy_eq : cy = ψ y := by
      change cy = (φ y) i₀
      rw [← hcy, Pi.smul_apply, he₀_i₀, smul_eq_mul, mul_one]
    apply φ.injective
    rw [← hcx, ← hcy, hcx_eq, hcy_eq, hxy]
  set A₀ : Set (ZMod p) := ψ '' A_star
  set B₀ : Set (ZMod p) := ψ '' B_star
  set C₀ : Set (ZMod p) := ψ '' C_star
  have hne_star : ∀ {X X_s : Set V}, X.Nonempty → X ⊆ (K : Set V) + X_s → X_s.Nonempty := by
    rintro X X_s ⟨x, hx⟩ hsub
    obtain ⟨_, _, y, hy, _⟩ := hsub hx
    exact ⟨y, hy⟩
  have hfib : ∀ {X X_s : Set V}, X ⊆ (K : Set V) + X_s →
      ∀ x ∈ φ '' X, x i₀ ∈ ψ '' X_s := by
    rintro X X_s hsub _ ⟨a, ha, rfl⟩
    obtain ⟨k, hk, y, hy, rfl⟩ := hsub ha
    have hsum_i₀ : (φ (k + y)) i₀ = ψ y := by
      change (φ (k + y)) i₀ = (φ y) i₀
      rw [map_add, Pi.add_apply, hφ_K k hk, zero_add]
    rw [hsum_i₀]
    exact mem_image_of_mem ψ hy
  have hA₀_card : A₀.ncard = A_star.ncard := (hinj_L.mono hAsL).ncard_image
  have hB₀_card : B₀.ncard = B_star.ncard := (hinj_L.mono hBsL).ncard_image
  have hC₀_card : C₀.ncard = C_star.ncard := (hinj_L.mono hCsL).ncard_image
  have hCA_eq : C₀ - A₀ = ψ '' (C_star - A_star) := by
    ext z
    simp only [A₀, C₀, mem_sub, mem_image]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨c - a, sub_mem_sub hc ha, map_sub ψ c a⟩
    · rintro ⟨_, ⟨c, hc, a, ha, rfl⟩, rfl⟩
      exact ⟨ψ c, ⟨c, hc, rfl⟩, ψ a, ⟨a, ha, rfl⟩, (map_sub ψ c a).symm⟩
  have hCA_sub_L : C_star - A_star ⊆ (L : Set V) := by
    rintro z hz
    obtain ⟨c, hc, a, ha, rfl⟩ := mem_sub.mp hz
    exact L.sub_mem (hCsL hc) (hAsL ha)
  have hdisj₀ : Disjoint (C₀ - A₀) B₀ := by
    rw [hCA_eq]
    refine disjoint_left.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    exact disjoint_left.mp hdisj_star hu (hinj_L (hCA_sub_L hu) (hBsL hv) huv.symm ▸ hv)
  have huniv₀ : (C₀ - A₀) ∪ B₀ = Set.univ := by
    rw [hCA_eq, ← image_union, ← hL_eq]
    refine eq_univ_iff_forall.mpr fun c ↦ ?_
    have hcL₀ : c • e₀ ∈ L₀ := Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    let l : L := eL.symm ⟨c • e₀, hcL₀⟩
    refine ⟨(l : V), l.2, ?_⟩
    have hφl : φ (l : V) = c • e₀ := by
      have happly : φ (l : V) = (eL l : V) := by
        change K₀.prodEquivOfIsCompl L₀ hKL₀
          ((eK.prodCongr eL) ((K.prodEquivOfIsCompl L hKL).symm l)) = _
        rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
        simp
      rw [happly]
      exact congrArg Subtype.val (eL.apply_symm_apply ⟨c • e₀, hcL₀⟩)
    have he₀_i₀ : e₀ i₀ = 1 := by
      dsimp only [e₀]
      exact Pi.single_eq_same (M := fun _ ↦ ZMod p) i₀ 1
    change (φ (l : V)) i₀ = c
    rw [hφl, Pi.smul_apply, he₀_i₀, smul_eq_mul, mul_one]
  exact ⟨φ, A₀, B₀, C₀, (hne_star hA hcovA).image ψ, (hne_star hB hcovB).image ψ,
    (hne_star hC hcovC).image ψ, hfib hcovA, hfib hcovB, hfib hcovC,
    by omega, hdisj₀, huniv₀⟩

/-- Coordinate-normalized Kneser stability on `Fin ℓ → ZMod p` (exact `ℝ` `zpow` form for all
`1 ≤ ℓ`): if `A, B, C ⊆ Fin ℓ → ZMod p` are nonempty with `Disjoint (A + B) C` and
`(p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ)`, there exist a
linear automorphism `φ : (Fin ℓ → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p)` and nonempty subsets
`A₀, B₀, C₀ ⊆ ZMod p` confining the first coordinates of `φ '' A`, `φ '' B`, `φ '' C` with
`A₀.ncard + B₀.ncard + C₀.ncard = p + 1`, `Disjoint (C₀ - A₀) B₀`, and
`(C₀ - A₀) ∪ B₀ = Set.univ`. -/
theorem exists_linearEquiv_and_subsets_zmod_of_disjoint_add
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ) {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ)) :
    ∃ (φ : (Fin ℓ → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p)) (A₀ B₀ C₀ : Set (ZMod p)),
      A₀.Nonempty ∧ B₀.Nonempty ∧ C₀.Nonempty ∧
      (∀ x ∈ φ '' A, x ⟨0, hℓ⟩ ∈ A₀) ∧
      (∀ x ∈ φ '' B, x ⟨0, hℓ⟩ ∈ B₀) ∧
      (∀ x ∈ φ '' C, x ⟨0, hℓ⟩ ∈ C₀) ∧
      A₀.ncard + B₀.ncard + C₀.ncard = p + 1 ∧
      Disjoint (C₀ - A₀) B₀ ∧
      (C₀ - A₀) ∪ B₀ = Set.univ := by
  have hcard' : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) <
      ((A.ncard + B.ncard + C.ncard : ℕ) : ℝ) := by push_cast; exact hcard
  exact exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_lt_mul hp hℓ hA hB hC hdisj
    ((zpow_bound_iff_lt_mul hp.pos hℓ).mp hcard')

/-- Coordinate-normalized Kneser stability on `Fin ℓ → ZMod p` for `2 ≤ ℓ` (`ℕ` power form): if
`(p ^ 2 + 1) * p ^ (ℓ - 2) < A.ncard + B.ncard + C.ncard` and `Disjoint (A + B) C`, there exist a
linear automorphism `φ : (Fin ℓ → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p)` and nonempty subsets
`A₀, B₀, C₀ ⊆ ZMod p` confining the first coordinates of `φ '' A`, `φ '' B`, `φ '' C` with
`A₀.ncard + B₀.ncard + C₀.ncard = p + 1`, `Disjoint (C₀ - A₀) B₀`, and
`(C₀ - A₀) ∪ B₀ = Set.univ`. -/
theorem exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_two_le
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : 2 ≤ ℓ) {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hdisj : Disjoint (A + B) C)
    (hcard : (p ^ 2 + 1) * p ^ (ℓ - 2) < A.ncard + B.ncard + C.ncard) :
    ∃ (φ : (Fin ℓ → ZMod p) ≃ₗ[ZMod p] (Fin ℓ → ZMod p)) (A₀ B₀ C₀ : Set (ZMod p)),
      A₀.Nonempty ∧ B₀.Nonempty ∧ C₀.Nonempty ∧
      (∀ x ∈ φ '' A, x ⟨0, by omega⟩ ∈ A₀) ∧
      (∀ x ∈ φ '' B, x ⟨0, by omega⟩ ∈ B₀) ∧
      (∀ x ∈ φ '' C, x ⟨0, by omega⟩ ∈ C₀) ∧
      A₀.ncard + B₀.ncard + C₀.ncard = p + 1 ∧
      Disjoint (C₀ - A₀) B₀ ∧
      (C₀ - A₀) ∪ B₀ = Set.univ :=
  exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_lt_mul hp (by omega) hA hB hC hdisj
    (lt_mul_of_two_le_bound hp.pos hℓ hcard)

/-! ### Difference-set covering and density bound for odd primes -/

private def headSlice {p ℓ : ℕ} (hℓ : 1 ≤ ℓ) (X : Set (Fin ℓ → ZMod p)) (i : ZMod p) :
    Set (LinearMap.ker (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin ℓ ↦ ZMod p) ⟨0, hℓ⟩)) :=
  {y | i • Pi.single ⟨0, hℓ⟩ 1 + (y : Fin ℓ → ZMod p) ∈ X}

private lemma ncard_eq_sum_headSlice_ncard {p ℓ : ℕ} [NeZero p] (hp : p.Prime) (hℓ : 1 ≤ ℓ)
    {X : Set (Fin ℓ → ZMod p)} {X₀f : Finset (ZMod p)}
    (hX : ∀ x ∈ X, x ⟨0, hℓ⟩ ∈ X₀f) :
    X.ncard = ∑ i ∈ X₀f, (headSlice hℓ X i).ncard ∧
      ∀ i : ZMod p, (headSlice hℓ X i).ncard ≤ p ^ (ℓ - 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  set i₀ : Fin ℓ := ⟨0, hℓ⟩
  set e₀ : Fin ℓ → ZMod p := Pi.single i₀ 1
  set K₀ : Submodule (ZMod p) (Fin ℓ → ZMod p) := LinearMap.ker (LinearMap.proj i₀)
  obtain ⟨_, _, hfinK₀⟩ := isCompl_ker_proj_span_single hp hℓ
  have hcard_K₀ : Nat.card K₀ = p ^ (ℓ - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := K₀), Nat.card_zmod, hfinK₀]
  have hslice_le : ∀ i : ZMod p, (headSlice hℓ X i).ncard ≤ p ^ (ℓ - 1) := fun i ↦ by
    calc (headSlice hℓ X i).ncard
        ≤ (Set.univ : Set K₀).ncard := ncard_le_ncard (subset_univ _) (toFinite _)
      _ = Nat.card K₀ := ncard_univ K₀
      _ = p ^ (ℓ - 1) := hcard_K₀
  let ψ : ZMod p × K₀ ≃ (Fin ℓ → ZMod p) :=
    { toFun := fun q ↦ q.1 • e₀ + (q.2 : Fin ℓ → ZMod p)
      invFun := fun x ↦ (x i₀, ⟨x - x i₀ • e₀, by
        change (x - x i₀ • e₀) i₀ = 0
        simp [e₀]⟩)
      left_inv := fun ⟨i, y⟩ ↦ by
        have hy0 : (y : Fin ℓ → ZMod p) i₀ = 0 := y.2
        have hi : (i • e₀ + (y : Fin ℓ → ZMod p)) i₀ = i := by simp [e₀, hy0]
        ext
        · exact hi
        · simp [hi]
      right_inv := fun x ↦ by simp }
  have hbij_fin : (ψ.symm '' X).toFinset =
      X₀f.biUnion (fun i ↦ ({i} : Finset (ZMod p)) ×ˢ (headSlice hℓ X i).toFinset) := by
    ext ⟨i, y⟩
    simp only [mem_toFinset, mem_image, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, hxX, hx_eq⟩
      have hx_app : ψ (i, y) = x := (ψ.symm_apply_eq.mp hx_eq).symm
      subst hx_app
      have hy0 : (y : Fin ℓ → ZMod p) i₀ = 0 := y.2
      have hi : (ψ (i, y)) i₀ = i := by simp [ψ, e₀, hy0]
      exact ⟨i, hi ▸ hX _ hxX, rfl, hxX⟩
    · rintro ⟨j, _, rfl, hy_in⟩
      exact ⟨ψ (i, y), hy_in, ψ.symm_apply_apply (i, y)⟩
  have hdisj_biUnion : (X₀f : Set (ZMod p)).PairwiseDisjoint
      (fun i ↦ ({i} : Finset (ZMod p)) ×ˢ (headSlice hℓ X i).toFinset) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨j, y⟩ h₁ h₂ ↦ hne ?_
    have hj₁ : j = i₁ := Finset.mem_singleton.mp (Finset.mem_product.mp h₁).1
    have hj₂ : j = i₂ := Finset.mem_singleton.mp (Finset.mem_product.mp h₂).1
    exact hj₁.symm.trans hj₂
  have hcard_eq : X.ncard = ∑ i ∈ X₀f, (headSlice hℓ X i).ncard := by
    calc X.ncard = (ψ.symm '' X).ncard := (ncard_image_of_injective X ψ.symm.injective).symm
      _ = #(ψ.symm '' X).toFinset := ncard_eq_toFinset_card' _
      _ = ∑ i ∈ X₀f, #(({i} : Finset (ZMod p)) ×ˢ (headSlice hℓ X i).toFinset) := by
          rw [hbij_fin, Finset.card_biUnion hdisj_biUnion]
      _ = ∑ i ∈ X₀f, (headSlice hℓ X i).ncard := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← ncard_eq_toFinset_card']
  exact ⟨hcard_eq, hslice_le⟩

private lemma headSlice_sub_eq_univ_of_ncard_add_gt {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ)
    {X Y : Set (Fin ℓ → ZMod p)} {i j : ZMod p}
    (hgt : p ^ (ℓ - 1) < (headSlice hℓ X i).ncard + (headSlice hℓ Y j).ncard) :
    headSlice hℓ X i - headSlice hℓ Y j = Set.univ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨_, _, hfinK₀⟩ := isCompl_ker_proj_span_single hp hℓ
  have hcard_K₀ : Nat.card (LinearMap.ker (LinearMap.proj (R := ZMod p)
      (φ := fun _ : Fin ℓ ↦ ZMod p) ⟨0, hℓ⟩)) = p ^ (ℓ - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hfinK₀]
  have hneg_card : (-headSlice hℓ Y j).ncard = (headSlice hℓ Y j).ncard := ncard_neg_eq _
  rw [sub_eq_add_neg]
  exact add_eq_univ_of_ncard_add_ncard_gt (by omega)

private lemma sub_self_eq_univ_of_def_lt {p ℓ : ℕ} (hp : p.Prime) (hℓ : 1 ≤ ℓ)
    {B' : Set (Fin ℓ → ZMod p)} {B₀f : Finset (ZMod p)}
    (hleB : ∀ i : ZMod p, (headSlice hℓ B' i).ncard ≤ p ^ (ℓ - 1))
    (hdefB_lt : ∑ i ∈ B₀f, (p ^ (ℓ - 1) - (headSlice hℓ B' i).ncard) < p ^ (ℓ - 1))
    (hB₀_two : 2 ≤ #B₀f) (hB₀_sub_univ : (B₀f : Set (ZMod p)) - (B₀f : Set (ZMod p)) = Set.univ) :
    B' - B' = Set.univ := by
  set i₀ : Fin ℓ := ⟨0, hℓ⟩
  set e₀ : Fin ℓ → ZMod p := Pi.single i₀ 1
  set K₀ : Submodule (ZMod p) (Fin ℓ → ZMod p) :=
    LinearMap.ker (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin ℓ ↦ ZMod p) i₀)
  let g : ZMod p → ℕ := fun k ↦ p ^ (ℓ - 1) - (headSlice hℓ B' k).ncard
  set defB := ∑ i ∈ B₀f, g i
  have hpair_B : ∀ {i j : ZMod p}, i ∈ B₀f → j ∈ B₀f → i ≠ j →
      headSlice hℓ B' i - headSlice hℓ B' j = Set.univ := by
    intro i j hi hj hne
    have hpair_sub : ({i, j} : Finset (ZMod p)) ⊆ B₀f := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · exact Finset.mem_singleton.mp hx' ▸ hj
    have hpair_le : g i + g j ≤ defB := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset hpair_sub
    have hgt : p ^ (ℓ - 1) < (headSlice hℓ B' i).ncard + (headSlice hℓ B' j).ncard := by
      dsimp only [g] at hpair_le
      have := hleB i
      have := hleB j
      omega
    exact headSlice_sub_eq_univ_of_ncard_add_gt hp hℓ hgt
  have hex_diag_B : ∃ i ∈ B₀f, headSlice hℓ B' i - headSlice hℓ B' i = Set.univ := by
    obtain ⟨i₁, hi₁, i₂, hi₂, hne₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < #B₀f)
    have hpair_sub : ({i₁, i₂} : Finset (ZMod p)) ⊆ B₀f := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi₁
      · exact Finset.mem_singleton.mp hx' ▸ hi₂
    have hpair_le : g i₁ + g i₂ ≤ defB := by
      rw [← Finset.sum_pair hne₁₂]
      exact Finset.sum_le_sum_of_subset hpair_sub
    have hsum_gt : p ^ (ℓ - 1) < (headSlice hℓ B' i₁).ncard + (headSlice hℓ B' i₂).ncard := by
      dsimp only [g] at hpair_le
      have := hleB i₁
      have := hleB i₂
      omega
    by_cases h1 : p ^ (ℓ - 1) < (headSlice hℓ B' i₁).ncard + (headSlice hℓ B' i₁).ncard
    · exact ⟨i₁, hi₁, headSlice_sub_eq_univ_of_ncard_add_gt hp hℓ h1⟩
    · have h2 : p ^ (ℓ - 1) < (headSlice hℓ B' i₂).ncard + (headSlice hℓ B' i₂).ncard := by omega
      exact ⟨i₂, hi₂, headSlice_sub_eq_univ_of_ncard_add_gt hp hℓ h2⟩
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  let y : K₀ := ⟨z - z i₀ • e₀, by change (z - z i₀ • e₀) i₀ = 0; simp [e₀]⟩
  by_cases hz0 : z i₀ = 0
  · obtain ⟨i, _, hdiag⟩ := hex_diag_B
    have hy_mem : y ∈ headSlice hℓ B' i - headSlice hℓ B' i := hdiag.symm ▸ mem_univ y
    obtain ⟨yb₁, hyb₁, yb₂, hyb₂, hy_eq⟩ := mem_sub.mp hy_mem
    refine mem_sub.mpr ⟨i • e₀ + (yb₁ : Fin ℓ → ZMod p), hyb₁,
      i • e₀ + (yb₂ : Fin ℓ → ZMod p), hyb₂, ?_⟩
    have hy_val : (yb₁ : Fin ℓ → ZMod p) - (yb₂ : Fin ℓ → ZMod p) = z - z i₀ • e₀ :=
      congrArg Subtype.val hy_eq
    calc (i • e₀ + (yb₁ : Fin ℓ → ZMod p)) - (i • e₀ + (yb₂ : Fin ℓ → ZMod p))
        = (yb₁ : Fin ℓ → ZMod p) - (yb₂ : Fin ℓ → ZMod p) := by abel
      _ = z - (0 : ZMod p) • e₀ := by rw [hy_val, hz0]
      _ = z := by rw [zero_smul, sub_zero]
  · have hz_mem : z i₀ ∈ (B₀f : Set (ZMod p)) - (B₀f : Set (ZMod p)) :=
      hB₀_sub_univ.symm ▸ mem_univ (z i₀)
    obtain ⟨i, hi, j, hj, hij⟩ := mem_sub.mp hz_mem
    have hne_ij : i ≠ j := fun heq ↦ hz0 (hij ▸ sub_eq_zero.mpr heq)
    have hy_mem : y ∈ headSlice hℓ B' i - headSlice hℓ B' j :=
      (hpair_B hi hj hne_ij).symm ▸ mem_univ y
    obtain ⟨yb₁, hyb₁, yb₂, hyb₂, hy_eq⟩ := mem_sub.mp hy_mem
    refine mem_sub.mpr ⟨i • e₀ + (yb₁ : Fin ℓ → ZMod p), hyb₁,
      j • e₀ + (yb₂ : Fin ℓ → ZMod p), hyb₂, ?_⟩
    have hy_val : (yb₁ : Fin ℓ → ZMod p) - (yb₂ : Fin ℓ → ZMod p) = z - z i₀ • e₀ :=
      congrArg Subtype.val hy_eq
    calc (i • e₀ + (yb₁ : Fin ℓ → ZMod p)) - (j • e₀ + (yb₂ : Fin ℓ → ZMod p))
        = (i - j) • e₀ + ((yb₁ : Fin ℓ → ZMod p) - (yb₂ : Fin ℓ → ZMod p)) := by
            rw [sub_smul]; abel
      _ = z i₀ • e₀ + (z - z i₀ • e₀) := by rw [hij, hy_val]
      _ = z := add_sub_cancel _ _

private lemma ncard_sub_eq_ncard_sub_mul_pow {p ℓ : ℕ} [NeZero p] (hp : p.Prime) (hℓ : 1 ≤ ℓ)
    {A' C' : Set (Fin ℓ → ZMod p)} {A₀f C₀f : Finset (ZMod p)}
    (hfibA : ∀ x ∈ A', x ⟨0, hℓ⟩ ∈ A₀f) (hfibC : ∀ x ∈ C', x ⟨0, hℓ⟩ ∈ C₀f)
    (hleA : ∀ i : ZMod p, (headSlice hℓ A' i).ncard ≤ p ^ (ℓ - 1))
    (hleC : ∀ i : ZMod p, (headSlice hℓ C' i).ncard ≤ p ^ (ℓ - 1))
    (hdefAC_lt : (∑ i ∈ A₀f, (p ^ (ℓ - 1) - (headSlice hℓ A' i).ncard)) +
      (∑ i ∈ C₀f, (p ^ (ℓ - 1) - (headSlice hℓ C' i).ncard)) < p ^ (ℓ - 1)) :
    (A' - C').ncard = ((A₀f : Set (ZMod p)) - (C₀f : Set (ZMod p))).ncard * p ^ (ℓ - 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  set i₀ : Fin ℓ := ⟨0, hℓ⟩
  set e₀ : Fin ℓ → ZMod p := Pi.single i₀ 1
  set K₀ : Submodule (ZMod p) (Fin ℓ → ZMod p) :=
    LinearMap.ker (LinearMap.proj (R := ZMod p) (φ := fun _ : Fin ℓ ↦ ZMod p) i₀)
  set D₀ : Set (ZMod p) := (A₀f : Set (ZMod p)) - (C₀f : Set (ZMod p))
  have hAC_eq : A' - C' = {z : Fin ℓ → ZMod p | z i₀ ∈ D₀} := by
    ext z
    simp only [D₀, mem_sub, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨a, ha, c, hc, rfl⟩
      exact ⟨a i₀, hfibA a ha, c i₀, hfibC c hc, rfl⟩
    · rintro ⟨i, hi, j, hj, hij⟩
      have hi_def : p ^ (ℓ - 1) - (headSlice hℓ A' i).ncard ≤
          ∑ k ∈ A₀f, (p ^ (ℓ - 1) - (headSlice hℓ A' k).ncard) :=
        Finset.single_le_sum (f := fun k ↦ p ^ (ℓ - 1) - (headSlice hℓ A' k).ncard)
          (fun _ _ ↦ Nat.zero_le _) hi
      have hj_def : p ^ (ℓ - 1) - (headSlice hℓ C' j).ncard ≤
          ∑ k ∈ C₀f, (p ^ (ℓ - 1) - (headSlice hℓ C' k).ncard) :=
        Finset.single_le_sum (f := fun k ↦ p ^ (ℓ - 1) - (headSlice hℓ C' k).ncard)
          (fun _ _ ↦ Nat.zero_le _) hj
      have hgt : p ^ (ℓ - 1) < (headSlice hℓ A' i).ncard + (headSlice hℓ C' j).ncard := by
        have := hleA i
        have := hleC j
        omega
      have huniv_ij := headSlice_sub_eq_univ_of_ncard_add_gt hp hℓ hgt
      let y : K₀ := ⟨z - z i₀ • e₀, by change (z - z i₀ • e₀) i₀ = 0; simp [e₀]⟩
      have hy_mem : y ∈ headSlice hℓ A' i - headSlice hℓ C' j := huniv_ij.symm ▸ mem_univ y
      obtain ⟨ya, hya, yc, hyc, hy_eq⟩ := mem_sub.mp hy_mem
      refine ⟨i • e₀ + (ya : Fin ℓ → ZMod p), hya, j • e₀ + (yc : Fin ℓ → ZMod p), hyc, ?_⟩
      have hy_val : (ya : Fin ℓ → ZMod p) - (yc : Fin ℓ → ZMod p) = z - z i₀ • e₀ :=
        congrArg Subtype.val hy_eq
      calc (i • e₀ + (ya : Fin ℓ → ZMod p)) - (j • e₀ + (yc : Fin ℓ → ZMod p))
          = (i - j) • e₀ + ((ya : Fin ℓ → ZMod p) - (yc : Fin ℓ → ZMod p)) := by
              rw [sub_smul]; abel
        _ = z i₀ • e₀ + (z - z i₀ • e₀) := by rw [hij, hy_val]
        _ = z := add_sub_cancel _ _
  rw [hAC_eq]
  obtain ⟨hsum_AC, _⟩ := ncard_eq_sum_headSlice_ncard hp hℓ
    (X := {z : Fin ℓ → ZMod p | z i₀ ∈ D₀}) (X₀f := D₀.toFinset)
    (fun _ hz ↦ mem_toFinset.mpr hz)
  obtain ⟨_, _, hfinK₀⟩ := isCompl_ker_proj_span_single hp hℓ
  have hcard_K₀ : Nat.card K₀ = p ^ (ℓ - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := K₀), Nat.card_zmod, hfinK₀]
  rw [hsum_AC]
  have hslice_univ : ∀ d ∈ D₀.toFinset,
      (headSlice hℓ {z : Fin ℓ → ZMod p | z i₀ ∈ D₀} d).ncard = p ^ (ℓ - 1) := by
    intro d hd
    have heq_u : headSlice hℓ {z : Fin ℓ → ZMod p | z i₀ ∈ D₀} d = Set.univ := by
      refine eq_univ_iff_forall.mpr fun y ↦ ?_
      have hy0 : (y : Fin ℓ → ZMod p) i₀ = 0 := y.2
      change (d • e₀ + (y : Fin ℓ → ZMod p)) i₀ ∈ D₀
      simpa [e₀, hy0] using mem_toFinset.mp hd
    rw [heq_u, ncard_univ, hcard_K₀]
  rw [Finset.sum_congr rfl hslice_univ, Finset.sum_const, smul_eq_mul, ← ncard_eq_toFinset_card']

/-- Difference-set covering and density bound on `Fin ℓ → ZMod p` for odd primes
(cleared-denominator `ℕ` form for all `1 ≤ ℓ`): if `A, B, C` are nonempty subsets of
`Fin ℓ → ZMod p` with `Disjoint (A + B) C`,
`(p ^ 2 + 1) * p ^ (ℓ - 1) < p * (A.ncard + B.ncard + C.ncard)`, and
`(A - C).ncard < B.ncard + p ^ (ℓ - 1)`, then `B - B = Set.univ` and
`A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1)`. -/
theorem sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_lt_mul
    {p ℓ : ℕ} (hp : p.Prime) (hodd : Odd p) (hℓ : 1 ≤ ℓ)
    {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (ha : Disjoint (A + B) C)
    (hb : (p ^ 2 + 1) * p ^ (ℓ - 1) < p * (A.ncard + B.ncard + C.ncard))
    (hc : (A - C).ncard < B.ncard + p ^ (ℓ - 1)) :
    B - B = Set.univ ∧ A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨φ, A₀, B₀, C₀, -, -, -, hfibA, hfibB, hfibC, hsum₀, hdisj₀, huniv₀⟩ :=
    exists_linearEquiv_and_subsets_zmod_of_disjoint_add_of_lt_mul hp hℓ hA hB hC ha hb
  set A' := φ '' A
  set B' := φ '' B
  set C' := φ '' C
  have hA'_card : A'.ncard = A.ncard := ncard_image_of_injective A φ.injective
  have hB'_card : B'.ncard = B.ncard := ncard_image_of_injective B φ.injective
  have hC'_card : C'.ncard = C.ncard := ncard_image_of_injective C φ.injective
  obtain ⟨hsumA, hleA⟩ :=
    ncard_eq_sum_headSlice_ncard hp hℓ (X₀f := A₀.toFinset) fun x hx ↦ mem_toFinset.mpr (hfibA x hx)
  obtain ⟨hsumB, hleB⟩ :=
    ncard_eq_sum_headSlice_ncard hp hℓ (X₀f := B₀.toFinset) fun x hx ↦ mem_toFinset.mpr (hfibB x hx)
  obtain ⟨hsumC, hleC⟩ :=
    ncard_eq_sum_headSlice_ncard hp hℓ (X₀f := C₀.toFinset) fun x hx ↦ mem_toFinset.mpr (hfibC x hx)
  set defA := ∑ i ∈ A₀.toFinset, (p ^ (ℓ - 1) - (headSlice hℓ A' i).ncard)
  set defB := ∑ i ∈ B₀.toFinset, (p ^ (ℓ - 1) - (headSlice hℓ B' i).ncard)
  set defC := ∑ i ∈ C₀.toFinset, (p ^ (ℓ - 1) - (headSlice hℓ C' i).ncard)
  have hdef_eq : ∀ (X' : Set (Fin ℓ → ZMod p)) (X₀ : Set (ZMod p)),
      X'.ncard = ∑ i ∈ X₀.toFinset, (headSlice hℓ X' i).ncard →
      (∀ i, (headSlice hℓ X' i).ncard ≤ p ^ (ℓ - 1)) →
      (∑ i ∈ X₀.toFinset, (p ^ (ℓ - 1) - (headSlice hℓ X' i).ncard)) + X'.ncard =
        X₀.ncard * p ^ (ℓ - 1) := by
    intro X' X₀ hsum hle
    rw [hsum, ← Finset.sum_add_distrib]
    have hcongr : ∑ i ∈ X₀.toFinset,
        ((p ^ (ℓ - 1) - (headSlice hℓ X' i).ncard) + (headSlice hℓ X' i).ncard) =
        ∑ _ ∈ X₀.toFinset, p ^ (ℓ - 1) :=
      Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    rw [hcongr, Finset.sum_const, smul_eq_mul, ← ncard_eq_toFinset_card']
  have hdefA_eq : defA + A.ncard = A₀.ncard * p ^ (ℓ - 1) :=
    hA'_card ▸ hdef_eq A' A₀ hsumA hleA
  have hdefB_eq : defB + B.ncard = B₀.ncard * p ^ (ℓ - 1) :=
    hB'_card ▸ hdef_eq B' B₀ hsumB hleB
  have hdefC_eq : defC + C.ncard = C₀.ncard * p ^ (ℓ - 1) :=
    hC'_card ▸ hdef_eq C' C₀ hsumC hleC
  have hdef_lt : defA + defB + defC < p ^ (ℓ - 1) := by
    have htot : (defA + defB + defC) + (A.ncard + B.ncard + C.ncard) = (p + 1) * p ^ (ℓ - 1) := by
      calc (defA + defB + defC) + (A.ncard + B.ncard + C.ncard)
          = (defA + A.ncard) + (defB + B.ncard) + (defC + C.ncard) := by ring
        _ = (A₀.ncard + B₀.ncard + C₀.ncard) * p ^ (ℓ - 1) := by
            rw [hdefA_eq, hdefB_eq, hdefC_eq]; ring
        _ = (p + 1) * p ^ (ℓ - 1) := by rw [hsum₀]
    have hmul : p * (defA + defB + defC) < p * p ^ (ℓ - 1) := by
      have hp_tot := congrArg (p * ·) htot
      have hp_rhs : p * ((p + 1) * p ^ (ℓ - 1)) = (p ^ 2 + 1) * p ^ (ℓ - 1) +
          (p - 1) * p ^ (ℓ - 1) := by
        have hp1 : 1 ≤ p := hp.pos
        zify [hp1]
        ring
      have hp_sub : (p - 1) * p ^ (ℓ - 1) < p * p ^ (ℓ - 1) :=
        (Nat.mul_lt_mul_right (pow_pos hp.pos _)).mpr (Nat.sub_lt hp.pos Nat.one_pos)
      rw [mul_add, hp_rhs] at hp_tot
      omega
    exact (Nat.mul_lt_mul_left hp.pos).mp hmul
  have hAC_card : (A - C).ncard = (A₀ - C₀).ncard * p ^ (ℓ - 1) := by
    have himg : φ '' (A - C) = A' - C' := by
      ext z
      simp only [A', C', mem_image, mem_sub]
      constructor
      · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩
        exact ⟨φ a, ⟨a, ha, rfl⟩, φ c, ⟨c, hc, rfl⟩, (map_sub φ a c).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
        exact ⟨a - c, sub_mem_sub ha hc, map_sub φ a c⟩
    rw [← ncard_image_of_injective (A - C) φ.injective, himg]
    have hcard_f := ncard_sub_eq_ncard_sub_mul_pow hp hℓ
      (fun x hx ↦ mem_toFinset.mpr (hfibA x hx)) (fun x hx ↦ mem_toFinset.mpr (hfibC x hx))
      hleA hleC (by omega)
    simpa only [coe_toFinset] using hcard_f
  have hpow_pos : 0 < p ^ (ℓ - 1) := pow_pos hp.pos _
  have hAC_le_B₀ : (A₀ - C₀).ncard ≤ B₀.ncard := by
    have hB_le : B.ncard ≤ B₀.ncard * p ^ (ℓ - 1) := by omega
    have hlt : (A₀ - C₀).ncard * p ^ (ℓ - 1) < (B₀.ncard + 1) * p ^ (ℓ - 1) := by
      calc (A₀ - C₀).ncard * p ^ (ℓ - 1) = (A - C).ncard := hAC_card.symm
        _ < B.ncard + p ^ (ℓ - 1) := hc
        _ ≤ B₀.ncard * p ^ (ℓ - 1) + p ^ (ℓ - 1) := by omega
        _ = (B₀.ncard + 1) * p ^ (ℓ - 1) := by ring
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right hpow_pos).mp hlt)
  have hCA_eq_AC : (C₀ - A₀).ncard = (A₀ - C₀).ncard := by
    rw [← neg_sub C₀ A₀, ncard_neg_eq]
  have hp_sum : (C₀ - A₀).ncard + B₀.ncard = p := by
    rw [← ncard_union_eq hdisj₀, huniv₀, ncard_univ, Nat.card_zmod]
  obtain ⟨k_odd, hk_odd⟩ := hodd
  have hp_ge_three : 3 ≤ p := by
    have hp2 := hp.two_le
    omega
  have hB₀_ge : (p + 1) / 2 ≤ B₀.ncard := by omega
  have hB₀_two : 2 ≤ #B₀.toFinset := by rw [← ncard_eq_toFinset_card']; omega
  have hB₀_sub_univ : B₀ - B₀ = Set.univ := by
    rw [sub_eq_add_neg]
    have hnegB : (-B₀).ncard = B₀.ncard := ncard_neg_eq B₀
    have hcard_zp : Nat.card (ZMod p) = p := Nat.card_zmod p
    exact add_eq_univ_of_ncard_add_ncard_gt (by omega)
  have hB'_sub_univ : B' - B' = Set.univ :=
    sub_self_eq_univ_of_def_lt hp hℓ hleB (by omega) hB₀_two
      (by simpa only [coe_toFinset] using hB₀_sub_univ)
  have hBB_univ : B - B = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    have hx_mem : φ x ∈ B' - B' := hB'_sub_univ.symm ▸ mem_univ (φ x)
    obtain ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, hsub_eq⟩ := mem_sub.mp hx_mem
    rw [← map_sub φ b₁ b₂] at hsub_eq
    exact mem_sub.mpr ⟨b₁, hb₁, b₂, hb₂, φ.injective hsub_eq⟩
  have hAC_bound : A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1) := by
    have hAC₀ : A₀.ncard + C₀.ncard ≤ (p + 1) / 2 := by omega
    calc A.ncard + C.ncard ≤ A₀.ncard * p ^ (ℓ - 1) + C₀.ncard * p ^ (ℓ - 1) := by omega
      _ = (A₀.ncard + C₀.ncard) * p ^ (ℓ - 1) := by ring
      _ ≤ (p + 1) / 2 * p ^ (ℓ - 1) := Nat.mul_le_mul_right _ hAC₀
  exact ⟨hBB_univ, hAC_bound⟩

/-- Difference-set covering and density bound on `Fin ℓ → ZMod p` for odd primes (exact `ℝ` `zpow`
form for all `1 ≤ ℓ`): if `p` is an odd prime, `1 ≤ ℓ`, and `A, B, C ⊆ Fin ℓ → ZMod p` are nonempty
subsets satisfying `(a)` `Disjoint (A + B) C`,
`(b)` `(p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ)`, and
`(c)` `(A - C).ncard < B.ncard + p ^ (ℓ - 1)`, then `B - B = Set.univ` and
`A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1)`. -/
theorem sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add
    {p ℓ : ℕ} (hp : p.Prime) (hodd : Odd p) (hℓ : 1 ≤ ℓ)
    {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (ha : Disjoint (A + B) C)
    (hb : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ))
    (hc : (A - C).ncard < B.ncard + p ^ (ℓ - 1)) :
    B - B = Set.univ ∧ A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1) := by
  have hb' : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) <
      ((A.ncard + B.ncard + C.ncard : ℕ) : ℝ) := by push_cast; exact hb
  exact sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_lt_mul hp hodd hℓ hA hB hC ha
    ((zpow_bound_iff_lt_mul hp.pos hℓ).mp hb') hc

/-- Division-free form of `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add`: under the
same hypotheses for an odd prime `p` and `1 ≤ ℓ`, `B - B = Set.univ` and
`2 * (A.ncard + C.ncard) ≤ (p + 1) * p ^ (ℓ - 1)`. -/
theorem sub_self_eq_univ_and_two_mul_ncard_add_ncard_le_of_disjoint_add
    {p ℓ : ℕ} (hp : p.Prime) (hodd : Odd p) (hℓ : 1 ≤ ℓ)
    {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (ha : Disjoint (A + B) C)
    (hb : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ))
    (hc : (A - C).ncard < B.ncard + p ^ (ℓ - 1)) :
    B - B = Set.univ ∧ 2 * (A.ncard + C.ncard) ≤ (p + 1) * p ^ (ℓ - 1) := by
  obtain ⟨hBB, hAC⟩ :=
    sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add hp hodd hℓ hA hB hC ha hb hc
  obtain ⟨k, rfl⟩ := hodd
  have htwo : 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 1 + 1 := by omega
  refine ⟨hBB, ?_⟩
  calc 2 * (A.ncard + C.ncard)
      ≤ 2 * ((2 * k + 1 + 1) / 2 * (2 * k + 1) ^ (ℓ - 1)) := Nat.mul_le_mul_left 2 hAC
    _ = (2 * ((2 * k + 1 + 1) / 2)) * (2 * k + 1) ^ (ℓ - 1) := by ring
    _ = (2 * k + 1 + 1) * (2 * k + 1) ^ (ℓ - 1) := by rw [htwo]

/-- Difference-set covering and density bound on `Fin ℓ → ZMod p` for odd primes and `2 ≤ ℓ`
(`ℕ` power form): if `(p ^ 2 + 1) * p ^ (ℓ - 2) < A.ncard + B.ncard + C.ncard`,
`Disjoint (A + B) C`, and `(A - C).ncard < B.ncard + p ^ (ℓ - 1)`, then `B - B = Set.univ` and
`A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1)`. -/
theorem sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_two_le
    {p ℓ : ℕ} (hp : p.Prime) (hodd : Odd p) (hℓ : 2 ≤ ℓ)
    {A B C : Set (Fin ℓ → ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (ha : Disjoint (A + B) C)
    (hb : (p ^ 2 + 1) * p ^ (ℓ - 2) < A.ncard + B.ncard + C.ncard)
    (hc : (A - C).ncard < B.ncard + p ^ (ℓ - 1)) :
    B - B = Set.univ ∧ A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1) :=
  sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add_of_lt_mul hp hodd (by omega) hA hB hC ha
    (lt_mul_of_two_le_bound hp.pos hℓ hb) hc

/-- Coordinate-free difference-set covering and density bound in any finite `ZMod p`-vector space
`V` for an odd prime `p`: if `A, B, C ⊆ V` are nonempty subsets satisfying `Disjoint (A + B) C`,
`(p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℤ) - 2) <
(A.ncard + B.ncard + C.ncard : ℝ)`, and
`(A - C).ncard < B.ncard + p ^ (Module.finrank (ZMod p) V - 1)`, then `B - B = Set.univ` and
`A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (Module.finrank (ZMod p) V - 1)`. -/
theorem sub_self_eq_univ_and_ncard_add_ncard_le_module_of_disjoint_add
    {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    {A B C : Set V} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (ha : Disjoint (A + B) C)
    (hb : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((Module.finrank (ZMod p) V : ℤ) - 2) <
      (A.ncard + B.ncard + C.ncard : ℝ))
    (hc : (A - C).ncard < B.ncard + p ^ (Module.finrank (ZMod p) V - 1)) :
    B - B = Set.univ ∧
      A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (Module.finrank (ZMod p) V - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Nontrivial V := nontrivial_of_nonempty_disjoint_add hA hB hC ha
  set ℓ := Module.finrank (ZMod p) V
  have hℓ : 1 ≤ ℓ := Module.finrank_pos
  let e : V ≃ₗ[ZMod p] (Fin ℓ → ZMod p) :=
    LinearEquiv.ofFinrankEq V (Fin ℓ → ZMod p) (finrank_fin_fun_zmod hp).symm
  have hA_card : (e '' A).ncard = A.ncard := ncard_image_of_injective A e.injective
  have hB_card : (e '' B).ncard = B.ncard := ncard_image_of_injective B e.injective
  have hC_card : (e '' C).ncard = C.ncard := ncard_image_of_injective C e.injective
  have ha' : Disjoint (e '' A + e '' B) (e '' C) := by
    refine disjoint_left.mpr ?_
    rintro _ hzAB ⟨c, hc, rfl⟩
    obtain ⟨_, ⟨a, haA, rfl⟩, _, ⟨b, hbB, rfl⟩, hab⟩ := mem_add.mp hzAB
    rw [← map_add e a b] at hab
    exact disjoint_left.mp ha (add_mem_add haA hbB) (e.injective hab ▸ hc)
  have hb' : (p ^ 2 + 1 : ℝ) * (p : ℝ) ^ ((ℓ : ℤ) - 2) <
      ((e '' A).ncard + (e '' B).ncard + (e '' C).ncard : ℝ) := by
    rwa [hA_card, hB_card, hC_card]
  have hsub_img : e '' A - e '' C = e '' (A - C) := by
    ext z
    simp only [mem_sub, mem_image]
    constructor
    · rintro ⟨_, ⟨a, haA, rfl⟩, _, ⟨c, hcC, rfl⟩, rfl⟩
      exact ⟨a - c, sub_mem_sub haA hcC, map_sub e a c⟩
    · rintro ⟨_, ⟨a, haA, c, hcC, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, haA, rfl⟩, e c, ⟨c, hcC, rfl⟩, (map_sub e a c).symm⟩
  have hc' : (e '' A - e '' C).ncard < (e '' B).ncard + p ^ (ℓ - 1) := by
    rwa [hsub_img, ncard_image_of_injective (A - C) e.injective, hB_card]
  obtain ⟨hBB', hAC'⟩ := sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add hp hodd hℓ
    (hA.image e) (hB.image e) (hC.image e) ha' hb' hc'
  refine ⟨?_, by rwa [hA_card, hC_card] at hAC'⟩
  refine eq_univ_iff_forall.mpr fun v ↦ ?_
  have hv : e v ∈ e '' B - e '' B := hBB'.symm ▸ mem_univ (e v)
  obtain ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, hbeq⟩ := mem_sub.mp hv
  rw [← map_sub e b₁ b₂] at hbeq
  exact mem_sub.mpr ⟨b₁, hb₁, b₂, hb₂, e.injective hbeq⟩

/-! ### Non-vacuity and simultaneous sharpness witness -/

/-- Concrete witness in `Fin 2 → ZMod 3` (`p = 3`, `ℓ = 2`) simultaneously satisfying all
hypotheses of `Set.sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add` and attaining exact
equality in both `A.ncard + B.ncard + C.ncard ≤ (p + 1) * p ^ (ℓ - 1)` (`12 = 12`) and
`A.ncard + C.ncard ≤ (p + 1) / 2 * p ^ (ℓ - 1)` (`6 = 6`). -/
theorem exists_sharp_triple_fin_two_zmod_three :
    ∃ A B C : Set (Fin 2 → ZMod 3),
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint (A + B) C ∧
      (3 ^ 2 + 1 : ℝ) * (3 : ℝ) ^ ((2 : ℤ) - 2) < (A.ncard + B.ncard + C.ncard : ℝ) ∧
      (A - C).ncard < B.ncard + 3 ^ (2 - 1) ∧
      A.ncard + B.ncard + C.ncard = (3 + 1) * 3 ^ (2 - 1) ∧
      B - B = Set.univ ∧
      A.ncard + C.ncard = (3 + 1) / 2 * 3 ^ (2 - 1) := by
  let Af : Finset (Fin 2 → ZMod 3) := Finset.univ.filter fun x ↦ x 0 = 0
  let Bf : Finset (Fin 2 → ZMod 3) := Finset.univ.filter fun x ↦ x 0 ≠ 0
  let A : Set (Fin 2 → ZMod 3) := Af
  let B : Set (Fin 2 → ZMod 3) := Bf
  have hcards : #Af = 3 ∧ #Bf = 6 ∧ #(Af - Af) = 3 ∧ Disjoint (Af + Bf) Af := by decide
  obtain ⟨hA_c, hB_c, hAA_c, hdisj_f⟩ := hcards
  refine ⟨A, B, A, ?_⟩
  have hA_nc : A.ncard = 3 := by rw [ncard_coe_finset, hA_c]
  have hB_nc : B.ncard = 6 := by rw [ncard_coe_finset, hB_c]
  have hAA_nc : (A - A).ncard = 3 := by
    change ((Af : Set (Fin 2 → ZMod 3)) - (Af : Set (Fin 2 → ZMod 3))).ncard = 3
    rw [← Finset.coe_sub, ncard_coe_finset, hAA_c]
  have hA_ne : A.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hB_ne : B.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hdisj : Disjoint (A + B) A := by
    change Disjoint ((Af : Set (Fin 2 → ZMod 3)) + (Bf : Set (Fin 2 → ZMod 3)))
      (Af : Set (Fin 2 → ZMod 3))
    rw [← Finset.coe_add, Finset.disjoint_coe]
    exact hdisj_f
  have hb : (3 ^ 2 + 1 : ℝ) * (3 : ℝ) ^ ((2 : ℤ) - 2) < (A.ncard + B.ncard + A.ncard : ℝ) := by
    rw [hA_nc, hB_nc]
    norm_num
  have hc : (A - A).ncard < B.ncard + 3 ^ (2 - 1) := by
    rw [hAA_nc, hB_nc]
    omega
  have hp3 : Nat.Prime 3 := by decide
  have hodd3 : Odd 3 := by decide
  obtain ⟨hBB, _⟩ := sub_self_eq_univ_and_ncard_add_ncard_le_of_disjoint_add hp3 hodd3 (by omega)
    hA_ne hB_ne hA_ne hdisj hb hc
  exact ⟨hA_ne, hB_ne, hA_ne, hdisj, hb, hc, by omega, hBB, by omega⟩

end Set

end Papers.arxiv_2408_11232
