module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Allen, José J. La Luz, Stephen
   Majewicz, Marcos Zyman, "Pseudocentralizers and the Chermak Delgado Measure of the Mod
   $p^{n}$ Heisenberg Group", arXiv:2405.07080, https://arxiv.org/abs/2405.07080. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2405_07080.InjectiveSets

import Mathlib.Tactic.IntervalCases
import TauCeti.GroupTheory.GroupExtension.Of.Surjective


/-!
# Chermak–Delgado and Pseudo Chermak–Delgado Measures of $\mathcal{H}(p^n)$

Formalization under standard Lean axioms of the pseudocentralizer specializations, Chermak–Delgado
and pseudo Chermak–Delgado measure identities, modular lattice structure, inverse-image theorem,
main theorem $m^*(\mathcal{H}(p^n)) = p^{4n}$, strict containment
$\mathcal{PCD}(\mathcal{H}(p^n)) \subsetneq \mathcal{CD}(\mathcal{H}(p^n))$, symmetric group
counterexample on $S_3$, and non-degenerate benchmarks of Allen–La Luz–Majewicz–Zyman
(`arXiv:2405.07080`).

## Main declarations

- **Extension & center specializations**: `modHeisenberg_finite`,
  `card_center_modHeisenberg_pow`, `pseudocentralizer_normal_of_normal_heisenbergProj`,
  `pseudocentralizer_extension_trivial_target`, `pseudocentralizer_extension_id`,
  `card_comap_heisenbergProj`, `heisenbergExtension_natCard_subgroup`.
- **Measure identities**: `chermakDelgadoMeasure_comap_heisenbergProj`,
  `chermakDelgadoMeasure_le_pseudo_heisenbergProj`,
  `maxChermakDelgadoMeasure_le_maxPseudo_heisenbergProj`,
  `pseudoChermakDelgadoMeasure_heisenbergExtension`,
  `pseudoChermakDelgadoMeasure_heisenbergProj`,
  `pseudoChermakDelgadoMeasure_comap_heisenbergExtension`,
  `pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure`,
  `pseudoChermakDelgadoMeasure_comap_heisenbergProj`.
- **Lattices, main theorem, and witnesses**:
  `heisenbergPseudoChermakDelgado_coe_mul_eq_sup`, `heisenbergPseudoDuality`,
  `isPseudoChermakDelgado_heisenbergProj_iff_exists_comap`,
  `pseudoChermakDelgadoOrderIso_heisenbergProj`, `maxChermakDelgadoMeasure_modHeisenberg_prime`,
  `maxChermakDelgadoMeasure_modHeisenberg_pow`, `maxChermakDelgadoMeasure_modHeisenberg_pow_all`,
  `maxPseudoChermakDelgadoMeasure_heisenbergProj`,
  `isChermakDelgado_of_isPseudoChermakDelgado_heisenbergProj`,
  `top_isChermakDelgado_modHeisenberg_pow`, `center_isChermakDelgado_modHeisenberg_pow`,
  `center_isChermakDelgado_and_not_isPseudoChermakDelgado_modHeisenberg_pow`,
  `perm_fin_three_pseudoChermakDelgado_not_subset_chermakDelgado`, `permFinThreeExtension`,
  `permFinThreeExtension_chermakDelgado_and_pseudo_witness`.
- **Concrete non-vacuity checks**: benchmarks on `ModHeisenberg (2 ^ 2)` and
  `ModHeisenberg (3 ^ 2)` attaining $\delta = 3, 2, 1$ and verifying joint hypothesis
  satisfiability.

All declarations live inside `namespace Papers.arxiv_2405_07080`.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Papers.arxiv_2405_07080

open Subgroup TauCeti

section Section3Specializations

/-- Finiteness of `ModHeisenberg r` for every `r > 0`. -/
theorem modHeisenberg_finite {r : ℕ} (hr : 0 < r) : Finite (ModHeisenberg r) := by
  have : NeZero r := ⟨hr.ne'⟩
  infer_instance

/-- For `r > 1`, the center of `ModHeisenberg r` has cardinality `r`. -/
theorem card_center_modHeisenberg_of_one_lt {r : ℕ} (hr : 1 < r) :
    Nat.card ↥(center (ModHeisenberg r)) = r := by
  have : NeZero r := ⟨by omega⟩
  let e : ↥(center (ModHeisenberg r)) ≃ ZMod r :=
    { toFun := fun g ↦ g.1.z
      invFun := fun z ↦ ⟨mkVec 0 z 0, mem_center_iff.mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        obtain ⟨hx, hy⟩ := mem_center_iff.mp hg
        exact Subtype.ext (HeisenbergGroup.ext hx.symm hy.symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- The center of `ModHeisenberg 1` has cardinality `1`. -/
theorem card_center_modHeisenberg_one :
    Nat.card ↥(center (ModHeisenberg 1)) = 1 := by
  have : Subsingleton (ModHeisenberg 1) := ⟨fun a b ↦
    HeisenbergGroup.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩
  exact Nat.card_unique

/-- For every prime `p` and `n : ℕ`, `|Z(ℋ(p^n))| = p ^ n`. -/
theorem card_center_modHeisenberg_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.card ↥(center (ModHeisenberg (p ^ n))) = p ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [pow_zero]; exact card_center_modHeisenberg_one
  · exact card_center_modHeisenberg_of_one_lt (Nat.one_lt_pow hn0 hp.one_lt)

/-- The pseudocentralizer of a normal subgroup `H ◁ ℋ(p^n)` relative to `heisenbergProj p n`
is normal in `ℋ(p^n)`. -/
theorem pseudocentralizer_normal_of_normal_heisenbergProj {p n : ℕ}
    (H : Subgroup (ModHeisenberg (p ^ n))) [H.Normal] :
    (Subgroup.pseudocentralizer (heisenbergProj p n)
      (H : Set (ModHeisenberg (p ^ n)))).Normal :=
  Subgroup.pseudocentralizer_normal_of_normal (heisenbergProj p n) H

/-- The short exact sequence `1 → G →^{id} G → 1 → 1`. -/
def trivialTargetExtension (G : Type*) [Group G] : GroupExtension G G Unit where
  inl := MonoidHom.id G
  rightHom := 1
  inl_injective := Function.injective_id
  range_inl_eq_ker_rightHom := by
    ext x
    simp [MonoidHom.mem_range]
  rightHom_surjective := fun _ ↦ ⟨1, rfl⟩

theorem trivialTargetExtension_def (G : Type*) [Group G] :
    trivialTargetExtension G =
      ⟨MonoidHom.id G, 1, Function.injective_id, by
        ext x; simp [MonoidHom.mem_range], fun _ ↦ ⟨1, rfl⟩⟩ := rfl

@[simp]
theorem trivialTargetExtension_inl (G : Type*) [Group G] :
    (trivialTargetExtension G).inl = MonoidHom.id G := rfl

@[simp]
theorem trivialTargetExtension_rightHom (G : Type*) [Group G] :
    (trivialTargetExtension G).rightHom = (1 : G →* Unit) := rfl

/-- **Example (1) (trivial-target extension)**: in `1 → G →^{id} G → 1 → 1`, the
pseudocentralizer of every `H ≤ G` equals `⊤`. -/
theorem pseudocentralizer_extension_trivial_target (G : Type*) [Group G] (H : Subgroup G) :
    Subgroup.pseudocentralizer (trivialTargetExtension G).rightHom (H : Set G) = ⊤ :=
  Subgroup.pseudocentralizer_trivial _ _

/-- The short exact sequence `1 → 1 → G →^{id} G → 1`. -/
def trivialKerExtension (G : Type*) [Group G] : GroupExtension Unit G G where
  inl := 1
  rightHom := MonoidHom.id G
  inl_injective := fun _ _ _ ↦ rfl
  range_inl_eq_ker_rightHom := by
    ext x
    simp
  rightHom_surjective := Function.surjective_id

theorem trivialKerExtension_def (G : Type*) [Group G] :
    trivialKerExtension G =
      ⟨1, MonoidHom.id G, fun _ _ _ ↦ rfl, by
        ext x; simp, Function.surjective_id⟩ := rfl

@[simp]
theorem trivialKerExtension_inl (G : Type*) [Group G] :
    (trivialKerExtension G).inl = (1 : Unit →* G) := rfl

@[simp]
theorem trivialKerExtension_rightHom (G : Type*) [Group G] :
    (trivialKerExtension G).rightHom = MonoidHom.id G := rfl

/-- **Example (2) (identity projection)**: in `1 → 1 → G →^{id} G → 1`, the pseudocentralizer
of every `H ≤ G` coincides with its centralizer `C(H)`. -/
theorem pseudocentralizer_extension_id (G : Type*) [Group G] (H : Subgroup G) :
    Subgroup.pseudocentralizer (trivialKerExtension G).rightHom (H : Set G) =
      centralizer (H : Set G) := by
  rw [trivialKerExtension_rightHom, Subgroup.pseudocentralizer_id]

/-- For any group extension `1 → G₁ → G → G₂ → 1` with commutative quotient `G₂`, the
pseudocentralizer of every `H ≤ G` equals `⊤`. -/
theorem pseudocentralizer_extension_abelian {G₁ G G₂ : Type*} [Group G₁] [Group G] [Group G₂]
    [IsMulCommutative G₂] (E : GroupExtension G₁ G G₂) (H : Subgroup G) :
    Subgroup.pseudocentralizer E.rightHom (H : Set G) = ⊤ :=
  Subgroup.pseudocentralizer_eq_top_of_isMulCommutative E.rightHom (H : Set G)

theorem heisenbergExtension_inl {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (heisenbergExtension hp hn).inl = heisenbergKernelIncl hp hn := rfl

theorem heisenbergExtension_rightHom {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    (heisenbergExtension hp hn).rightHom = heisenbergProj p n := rfl

/-- Direct specialization of **Theorem `L1`** to `heisenbergExtension` (`2 ≤ n`). -/
theorem heisenbergExtension_natCard_subgroup {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    Nat.card H =
      Nat.card ↥((H ⊓ (heisenbergProj p n).ker).comap (heisenbergKernelIncl hp hn)) *
        Nat.card ↥(H.map (heisenbergProj p n)) := by
  simpa only [heisenbergExtension_inl, heisenbergExtension_rightHom] using
    (heisenbergExtension hp hn).natCard_subgroup_eq_mul H

/-- Preimage cardinality along `heisenbergProj p n` for any `p.Prime` and `1 ≤ n`:
`|q⁻¹(H)| = p³ * |H|`. -/
theorem card_comap_heisenbergProj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ (n - 1)))) :
    Nat.card ↥(H.comap (heisenbergProj p n)) = p ^ 3 * Nat.card H := by
  let E := GroupExtension.ofSurjective (heisenbergProj_surjective p n)
  have hmul := E.natCard_subgroup_eq_mul (H.comap (heisenbergProj p n))
  have hmap : (H.comap (heisenbergProj p n)).map (heisenbergProj p n) = H :=
    Subgroup.map_comap_eq_self
      (by rw [MonoidHom.range_eq_top.mpr (heisenbergProj_surjective p n)]; exact le_top)
  have hinf : H.comap (heisenbergProj p n) ⊓ (heisenbergProj p n).ker =
      (heisenbergProj p n).ker :=
    inf_of_le_right (Subgroup.ker_le_comap (heisenbergProj p n) H)
  have hcomap_ker : ((heisenbergProj p n).ker).comap (heisenbergProj p n).ker.subtype = ⊤ := by
    ext x
    simp
  rw [GroupExtension.ofSurjective_rightHom, GroupExtension.ofSurjective_inl, hmap, hinf,
    hcomap_ker, Subgroup.card_top, card_ker_heisenbergProj hp hn] at hmul
  exact hmul

end Section3Specializations

section Section7Measures

private lemma natCard_multiplicative_zmod_cube {p : ℕ} (hp : p.Prime) :
    Nat.card (Multiplicative (ZMod p × ZMod p × ZMod p)) = p ^ 3 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

/-- **Lemma `pre-p-n`**: for any prime `p`, `n ≥ 1`, and `H ≤ ℋ(p^{n-1})`,
`m(q⁻¹(H)) = p⁴ m(H)`. -/
theorem chermakDelgadoMeasure_comap_heisenbergProj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ (n - 1)))) :
    (H.comap (heisenbergProj p n)).chermakDelgadoMeasure = p ^ 4 * H.chermakDelgadoMeasure := by
  have hmap : (H.comap (heisenbergProj p n)).map (heisenbergProj p n) = H :=
    Subgroup.map_comap_eq_self
      (by rw [MonoidHom.range_eq_top.mpr (heisenbergProj_surjective p n)]; exact le_top)
  obtain ⟨I, hI⟩ := exists_isInjectiveSetForSubgroup hp (H.comap (heisenbergProj p n))
  have hncard : I.ncard = 2 := injectiveSet_comap_heisenbergProj_ncard hp hn H hI
  have hdelta : delta (H.comap (heisenbergProj p n)) = 1 := by
    rw [delta_eq_three_sub_ncard hp hn hI, hncard]
  rw [Subgroup.chermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_def,
    card_comap_heisenbergProj hp hn H, card_centralizer_eq_pow_delta_mul hp hn, hmap, hdelta,
    pow_one]
  ring

/-- **Lemma `compare` (subgroup measure specialization to `heisenbergProj`)**:
`m(H) ≤ m_s(H; q)` for every `H ≤ ℋ(p^n)`. -/
theorem chermakDelgadoMeasure_le_pseudo_heisenbergProj {p n : ℕ} (hp : p.Prime)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    H.chermakDelgadoMeasure ≤ H.pseudoChermakDelgadoMeasure (heisenbergProj p n) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  exact H.chermakDelgadoMeasure_le_pseudoChermakDelgadoMeasure (heisenbergProj p n)

/-- **Lemma `compare` (maximum measure specialization to `heisenbergProj`)**:
`m*(ℋ(p^n)) ≤ m_s*(ℋ(p^n); q)`. -/
theorem maxChermakDelgadoMeasure_le_maxPseudo_heisenbergProj {p n : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ n)) ≤
      Group.maxPseudoChermakDelgadoMeasure (heisenbergProj p n) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  exact Group.maxChermakDelgadoMeasure_le_maxPseudoChermakDelgadoMeasure (heisenbergProj p n)

/-- **Lemma `relation1` (extension form for `n ≥ 2`)**:
`m_s(H) = m(q(H)) * p³ * |ker q ⊓ H|` via `heisenbergExtension`. -/
theorem pseudoChermakDelgadoMeasure_heisenbergExtension {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    H.pseudoChermakDelgadoMeasure (heisenbergProj p n) =
      (H.map (heisenbergProj p n)).chermakDelgadoMeasure * p ^ 3 *
        Nat.card ↥((heisenbergKernelIncl hp hn).range ⊓ H) := by
  have h := (heisenbergExtension hp hn).pseudoChermakDelgadoMeasure_eq H
  simpa only [heisenbergExtension_rightHom, heisenbergExtension_inl,
    natCard_multiplicative_zmod_cube hp] using h

/-- **Lemma `relation1` (all `n ≥ 1`)**:
`m_s(H) = m(q(H)) * p³ * |ker q ⊓ H|` for `heisenbergProj p n`. -/
theorem pseudoChermakDelgadoMeasure_heisenbergProj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    H.pseudoChermakDelgadoMeasure (heisenbergProj p n) =
      (H.map (heisenbergProj p n)).chermakDelgadoMeasure * p ^ 3 *
        Nat.card ↥((heisenbergProj p n).ker ⊓ H) := by
  let E := GroupExtension.ofSurjective (heisenbergProj_surjective p n)
  have h := E.pseudoChermakDelgadoMeasure_eq H
  simpa only [E, GroupExtension.ofSurjective_rightHom, GroupExtension.ofSurjective_inl,
    Subgroup.range_subtype, card_ker_heisenbergProj hp hn] using h

/-- **Corollary `relation2` (extension form for `n ≥ 2`)**:
`m_s(q⁻¹(H)) = m(H) * (p³)²` via `heisenbergExtension`. -/
theorem pseudoChermakDelgadoMeasure_comap_heisenbergExtension {p n : ℕ} (hp : p.Prime)
    (hn : 2 ≤ n) (H : Subgroup (ModHeisenberg (p ^ (n - 1)))) :
    (H.comap (heisenbergProj p n)).pseudoChermakDelgadoMeasure (heisenbergProj p n) =
      H.chermakDelgadoMeasure * (p ^ 3) ^ 2 := by
  have h := (heisenbergExtension hp hn).pseudoChermakDelgadoMeasure_comap H
  simpa only [heisenbergExtension_rightHom, natCard_multiplicative_zmod_cube hp] using h

/-- **Lemma `p-n`**: for every prime `p`, `n ≥ 1`, and `H ≤ ℋ(p^n)`,
`m_s(H) = p^{3 - δ(H)} * m(H)`. -/
theorem pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) (H : Subgroup (ModHeisenberg (p ^ n))) :
    H.pseudoChermakDelgadoMeasure (heisenbergProj p n) =
      p ^ (3 - delta H) * H.chermakDelgadoMeasure := by
  have hsum : 3 - delta H + delta H = 3 := by
    have hle := delta_le_three H
    omega
  rw [Subgroup.pseudoChermakDelgadoMeasure_def, Subgroup.chermakDelgadoMeasure_def,
    card_pseudocentralizer_heisenbergProj hp hn H, card_centralizer_eq_pow_delta_mul hp hn H]
  calc Nat.card H * (p ^ 3 * Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
          Set (ModHeisenberg (p ^ (n - 1))))))
      = p ^ 3 * (Nat.card H * Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
          Set (ModHeisenberg (p ^ (n - 1)))))) := by ring
    _ = (p ^ (3 - delta H) * p ^ delta H) * (Nat.card H *
          Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
            Set (ModHeisenberg (p ^ (n - 1)))))) := by
        rw [← pow_add, hsum]
    _ = p ^ (3 - delta H) * (Nat.card H * (p ^ delta H *
          Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
            Set (ModHeisenberg (p ^ (n - 1))))))) := by ring

/-- **Lemma `general-p-n`**: for every prime `p`, `n ≥ 1`, and `H ≤ ℋ(p^{n-1})`,
`m_s(q⁻¹(H)) = p⁶ * m(H)`. -/
theorem pseudoChermakDelgadoMeasure_comap_heisenbergProj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ (n - 1)))) :
    (H.comap (heisenbergProj p n)).pseudoChermakDelgadoMeasure (heisenbergProj p n) =
      p ^ 6 * H.chermakDelgadoMeasure := by
  let E := GroupExtension.ofSurjective (heisenbergProj_surjective p n)
  have h := E.pseudoChermakDelgadoMeasure_comap H
  rw [GroupExtension.ofSurjective_rightHom, card_ker_heisenbergProj hp hn] at h
  rw [h]
  ring

end Section7Measures

section Section8MainTheorem

/-- `𝒫𝒞𝒟(ℋ(p^n))` is closed under binary joins. -/
theorem heisenbergPseudoChermakDelgado_sup {p n : ℕ} (hp : p.Prime)
    {H L : Subgroup (ModHeisenberg (p ^ n))}
    (hH : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      H.IsPseudoChermakDelgado (heisenbergProj p n))
    (hL : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      L.IsPseudoChermakDelgado (heisenbergProj p n)) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (H ⊔ L).IsPseudoChermakDelgado (heisenbergProj p n) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  exact hH.sup hL

/-- `𝒫𝒞𝒟(ℋ(p^n))` is closed under binary meets. -/
theorem heisenbergPseudoChermakDelgado_inf {p n : ℕ} (hp : p.Prime)
    {H L : Subgroup (ModHeisenberg (p ^ n))}
    (hH : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      H.IsPseudoChermakDelgado (heisenbergProj p n))
    (hL : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      L.IsPseudoChermakDelgado (heisenbergProj p n)) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (H ⊓ L).IsPseudoChermakDelgado (heisenbergProj p n) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  exact hH.inf hL

/-- `𝒫𝒞𝒟(ℋ(p^n))` is closed under the pseudocentralizer operator `P`, which is involutive on
`𝒫𝒞𝒟(ℋ(p^n))`. -/
theorem heisenbergPseudoChermakDelgado_pseudocentralizer {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))}
    (hH : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      H.IsPseudoChermakDelgado (heisenbergProj p n)) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (Subgroup.pseudocentralizer (heisenbergProj p n)
      (H : Set (ModHeisenberg (p ^ n)))).IsPseudoChermakDelgado (heisenbergProj p n) ∧
      Subgroup.pseudocentralizer (heisenbergProj p n)
        ((Subgroup.pseudocentralizer (heisenbergProj p n)
          (H : Set (ModHeisenberg (p ^ n))) : Subgroup (ModHeisenberg (p ^ n))) :
            Set (ModHeisenberg (p ^ n))) = H := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  exact ⟨hH.pseudocentralizer, hH.pseudocentralizer_pseudocentralizer⟩

/-- Elements of the pseudo Chermak–Delgado lattice relative to `heisenbergProj p n` permute
setwise: `H * L = H ⊔ L`. -/
theorem heisenbergPseudoChermakDelgado_coe_mul_eq_sup {p n : ℕ} (hp : p.Prime)
    {H L : Subgroup (ModHeisenberg (p ^ n))}
    (hH : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      H.IsPseudoChermakDelgado (heisenbergProj p n))
    (hL : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      L.IsPseudoChermakDelgado (heisenbergProj p n)) :
    (H : Set (ModHeisenberg (p ^ n))) * (L : Set (ModHeisenberg (p ^ n))) =
      ((H ⊔ L : Subgroup (ModHeisenberg (p ^ n))) : Set (ModHeisenberg (p ^ n))) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  exact hH.coe_mul_eq_sup hL

/-- Involutive order anti-automorphism `P` on `PseudoChermakDelgado (heisenbergProj p n)`. -/
noncomputable def heisenbergPseudoDuality {p n : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (PseudoChermakDelgado (heisenbergProj p n))ᵒᵈ ≃o
      PseudoChermakDelgado (heisenbergProj p n) :=
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  PseudoChermakDelgado.pseudocentralizerOrderIso (heisenbergProj p n)

theorem heisenbergPseudoDuality_def {p n : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    heisenbergPseudoDuality hp =
      PseudoChermakDelgado.pseudocentralizerOrderIso (heisenbergProj p n) := rfl

theorem heisenbergPseudoDuality_apply {p n : ℕ} (hp : p.Prime)
    (H : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      (PseudoChermakDelgado (heisenbergProj p n))ᵒᵈ) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    heisenbergPseudoDuality hp H = (OrderDual.ofDual H).pseudocentralizer := rfl

/-- `PseudoChermakDelgado (heisenbergProj p n)` is a bounded modular lattice equipped with the
duality anti-isomorphism `P`. -/
theorem heisenbergPseudoChermakDelgado_lattice_duality {p n : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    Nonempty (IsModularLattice (PseudoChermakDelgado (heisenbergProj p n))) ∧
      Nonempty (BoundedOrder (PseudoChermakDelgado (heisenbergProj p n))) ∧
      Nonempty ((PseudoChermakDelgado (heisenbergProj p n))ᵒᵈ ≃o
        PseudoChermakDelgado (heisenbergProj p n)) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨heisenbergPseudoDuality hp⟩⟩

/-- **Theorem `inv-image` (predicate form)**: for any prime `p`, `n : ℕ`, and `K ≤ ℋ(p^n)`,
`K ∈ 𝒫𝒞𝒟(ℋ(p^n))` iff `K = q⁻¹(H)` for some `H ∈ 𝒞𝒟(ℋ(p^{n-1}))`. -/
theorem isPseudoChermakDelgado_heisenbergProj_iff_exists_comap {p n : ℕ} (hp : p.Prime)
    (K : Subgroup (ModHeisenberg (p ^ n))) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
    K.IsPseudoChermakDelgado (heisenbergProj p n) ↔
      ∃ H : Subgroup (ModHeisenberg (p ^ (n - 1))),
        H.IsChermakDelgado ∧ K = H.comap (heisenbergProj p n) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
  exact Subgroup.isPseudoChermakDelgado_iff_exists_comap (heisenbergProj_surjective p n) K

/-- **Theorem `inv-image` (lattice order isomorphism)**:
`ChermakDelgado (ModHeisenberg (p ^ (n - 1))) ≃o PseudoChermakDelgado (heisenbergProj p n)`. -/
noncomputable def pseudoChermakDelgadoOrderIso_heisenbergProj {p n : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    ChermakDelgado (ModHeisenberg (p ^ (n - 1))) ≃o
      PseudoChermakDelgado (heisenbergProj p n) :=
  have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  PseudoChermakDelgado.comapOrderIso (heisenbergProj_surjective p n)

theorem pseudoChermakDelgadoOrderIso_heisenbergProj_def {p n : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    pseudoChermakDelgadoOrderIso_heisenbergProj hp =
      PseudoChermakDelgado.comapOrderIso (heisenbergProj_surjective p n) := rfl

@[simp]
theorem toSubgroup_pseudoChermakDelgadoOrderIso_heisenbergProj {p n : ℕ} (hp : p.Prime)
    (H : have : Finite (ModHeisenberg (p ^ (n - 1))) :=
        modHeisenberg_finite (pow_pos hp.pos (n - 1))
      ChermakDelgado (ModHeisenberg (p ^ (n - 1)))) :
    have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (pseudoChermakDelgadoOrderIso_heisenbergProj hp H).toSubgroup =
      H.toSubgroup.comap (heisenbergProj p n) := rfl

theorem toSubgroup_pseudoChermakDelgadoOrderIso_heisenbergProj_symm {p n : ℕ} (hp : p.Prime)
    (K : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      PseudoChermakDelgado (heisenbergProj p n)) :
    have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    ((pseudoChermakDelgadoOrderIso_heisenbergProj hp).symm K).toSubgroup =
      K.toSubgroup.map (heisenbergProj p n) := rfl

/-- Maximum pseudo Chermak–Delgado measure of `ℋ(p^n)` in terms of `m*(ℋ(p^{n-1}))`:
`m_s*(ℋ(p^n)) = m*(ℋ(p^{n-1})) * p⁶`. -/
theorem maxPseudoChermakDelgadoMeasure_eq_of_heisenbergProj {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
    Group.maxPseudoChermakDelgadoMeasure (heisenbergProj p n) =
      Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ (n - 1))) * p ^ 6 := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
  change Group.maxPseudoChermakDelgadoMeasure (heisenbergProj p n) =
    Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ (n - 1))) * p ^ 6
  rw [Group.maxPseudoChermakDelgadoMeasure_eq_of_surjective (heisenbergProj_surjective p n),
    card_ker_heisenbergProj hp hn]
  ring

private lemma natCard_lt_of_lt_top_local {G : Type*} [Group G] [Finite G] {A : Subgroup G}
    (hA : A < ⊤) : Nat.card A < Nat.card G := by
  have hidx0 : A.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : A.index ≠ 1 := fun h1 ↦ hA.ne (Subgroup.index_eq_one.mp h1)
  calc Nat.card A = Nat.card A * 1 := (mul_one _).symm
    _ < Nat.card A * A.index := Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card G := A.card_mul_index

private lemma natCard_le_prime_sq_of_lt_top {p : ℕ} (hp : p.Prime)
    {A : Subgroup (ModHeisenberg p)} (hA : A < ⊤) : Nat.card A ≤ p ^ 2 := by
  have : Finite (ModHeisenberg p) := modHeisenberg_finite hp.pos
  have hdvd : Nat.card A ∣ p ^ 3 := by
    rw [← card_modHeisenberg p]
    exact Subgroup.card_subgroup_dvd_card A
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hlt : Nat.card A < p ^ 3 := by
    simpa only [card_modHeisenberg] using natCard_lt_of_lt_top_local hA
  rw [hk] at hlt ⊢
  have hk_lt : k < 3 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  exact Nat.pow_le_pow_right hp.pos (by omega)

/-- **Lemma `measure-p`**: for every prime `p`, `m*(ℋ(p)) = p⁴`. -/
theorem maxChermakDelgadoMeasure_modHeisenberg_prime {p : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg p) := modHeisenberg_finite hp.pos
    Group.maxChermakDelgadoMeasure (ModHeisenberg p) = p ^ 4 := by
  have : Finite (ModHeisenberg p) := modHeisenberg_finite hp.pos
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK⟩ := Group.exists_chermakDelgadoMeasure_eq_max (ModHeisenberg p)
    rw [← hK]
    rcases eq_or_lt_of_le (le_top : K ≤ ⊤) with rfl | hK_lt
    · rw [Subgroup.chermakDelgadoMeasure_top, card_modHeisenberg,
        card_center_modHeisenberg_of_one_lt hp.one_lt]
      ring_nf; exact le_rfl
    · have hK_le : Nat.card K ≤ p ^ 2 := natCard_le_prime_sq_of_lt_top hp hK_lt
      by_cases hZ : K ≤ center (ModHeisenberg p)
      · have hKZ : Nat.card K ≤ p := by
          calc Nat.card K ≤ Nat.card ↥(center (ModHeisenberg p)) :=
                Nat.card_le_card_of_injective (Subgroup.inclusion hZ)
                  (Subgroup.inclusion_injective hZ)
            _ = p := card_center_modHeisenberg_of_one_lt hp.one_lt
        have hC_le : Nat.card ↥(centralizer (K : Set (ModHeisenberg p))) ≤ p ^ 3 := by
          rw [← card_modHeisenberg p]
          exact Nat.card_le_card_of_injective (centralizer _).subtype Subtype.val_injective
        rw [Subgroup.chermakDelgadoMeasure_def]
        calc Nat.card K * Nat.card ↥(centralizer (K : Set (ModHeisenberg p)))
            ≤ p * p ^ 3 := Nat.mul_le_mul hKZ hC_le
          _ = p ^ 4 := by ring
      · have hC_lt : centralizer (K : Set (ModHeisenberg p)) < ⊤ :=
          lt_of_le_of_ne le_top fun htop ↦
            hZ (Subgroup.centralizer_eq_top_iff_subset.mp htop)
        have hC_le : Nat.card ↥(centralizer (K : Set (ModHeisenberg p))) ≤ p ^ 2 :=
          natCard_le_prime_sq_of_lt_top hp hC_lt
        rw [Subgroup.chermakDelgadoMeasure_def]
        calc Nat.card K * Nat.card ↥(centralizer (K : Set (ModHeisenberg p)))
            ≤ p ^ 2 * p ^ 2 := Nat.mul_le_mul hK_le hC_le
          _ = p ^ 4 := by ring
  · have hZ_meas : (center (ModHeisenberg p)).chermakDelgadoMeasure = p ^ 4 := by
      have hcent : centralizer (center (ModHeisenberg p) : Set (ModHeisenberg p)) = ⊤ :=
        Subgroup.centralizer_eq_top_iff_subset.mpr le_rfl
      rw [Subgroup.chermakDelgadoMeasure_def, hcent, Subgroup.card_top, card_modHeisenberg,
        card_center_modHeisenberg_of_one_lt hp.one_lt]
      ring
    exact hZ_meas ▸ Group.chermakDelgadoMeasure_le_max (center (ModHeisenberg p))

private lemma exists_pow_eq_chermakDelgadoMeasure {p n : ℕ} (hp : p.Prime)
    (K : Subgroup (ModHeisenberg (p ^ n))) :
    ∃ e : ℕ, K.chermakDelgadoMeasure = p ^ e := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  have hdvdK : Nat.card K ∣ p ^ (3 * n) := by
    rw [show p ^ (3 * n) = (p ^ n) ^ 3 by ring, ← card_modHeisenberg (p ^ n)]
    exact Subgroup.card_subgroup_dvd_card K
  have hdvdC : Nat.card ↥(centralizer (K : Set (ModHeisenberg (p ^ n)))) ∣ p ^ (3 * n) := by
    rw [show p ^ (3 * n) = (p ^ n) ^ 3 by ring, ← card_modHeisenberg (p ^ n)]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvdK
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvdC
  refine ⟨a + b, ?_⟩
  rw [Subgroup.chermakDelgadoMeasure_def, ha, hb, pow_add]

private def mulEquivModHeisenbergOfEq {r₁ r₂ : ℕ} (h : r₁ = r₂) :
    ModHeisenberg r₁ ≃* ModHeisenberg r₂ := by
  subst h
  exact MulEquiv.refl _

/-- **Theorem `MAIN`**: for every prime `p` and `n ≥ 1`, `m*(ℋ(p^n)) = p^{4n}`. -/
theorem maxChermakDelgadoMeasure_modHeisenberg_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ n)) = p ^ (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base =>
      have : Finite (ModHeisenberg (p ^ 1)) := modHeisenberg_finite (pow_pos hp.pos 1)
      have : Finite (ModHeisenberg p) := modHeisenberg_finite hp.pos
      have hp_eq := maxChermakDelgadoMeasure_modHeisenberg_prime hp
      have hcongr : Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ 1)) =
          Group.maxChermakDelgadoMeasure (ModHeisenberg p) :=
        MulEquiv.maxChermakDelgadoMeasure_congr (mulEquivModHeisenbergOfEq (pow_one p))
      change Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ 1)) = p ^ (4 * 1)
      rw [hcongr, hp_eq, mul_one]
  | succ m hm ih =>
      have : Finite (ModHeisenberg (p ^ (m + 1))) := modHeisenberg_finite (pow_pos hp.pos (m + 1))
      have : Finite (ModHeisenberg (p ^ m)) := modHeisenberg_finite (pow_pos hp.pos m)
      have hlow : p ^ (4 * (m + 1)) ≤
          Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ (m + 1))) := by
        have hZ : (center (ModHeisenberg (p ^ (m + 1)))).chermakDelgadoMeasure =
            p ^ (4 * (m + 1)) := by
          have hcent : centralizer (center (ModHeisenberg (p ^ (m + 1))) :
              Set (ModHeisenberg (p ^ (m + 1)))) = ⊤ :=
            Subgroup.centralizer_eq_top_iff_subset.mpr le_rfl
          rw [Subgroup.chermakDelgadoMeasure_def, hcent, Subgroup.card_top, card_modHeisenberg,
            card_center_modHeisenberg_pow hp (m + 1)]
          ring
        exact hZ ▸ Group.chermakDelgadoMeasure_le_max (center (ModHeisenberg (p ^ (m + 1))))
      refine le_antisymm ?_ hlow
      obtain ⟨K, hK⟩ := Group.exists_chermakDelgadoMeasure_eq_max (ModHeisenberg (p ^ (m + 1)))
      rw [← hK]
      have hmaxP : Group.maxPseudoChermakDelgadoMeasure (heisenbergProj p (m + 1)) =
          p ^ (4 * (m + 1) + 2) := by
        have h := maxPseudoChermakDelgadoMeasure_eq_of_heisenbergProj hp (by omega : 1 ≤ m + 1)
        change Group.maxPseudoChermakDelgadoMeasure (heisenbergProj p (m + 1)) =
          Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ m)) * p ^ 6 at h
        rw [h, ih, ← pow_add]
        congr 1
      have hKs_le : K.pseudoChermakDelgadoMeasure (heisenbergProj p (m + 1)) ≤
          p ^ (4 * (m + 1) + 2) :=
        hmaxP ▸ Group.pseudoChermakDelgadoMeasure_le_max (heisenbergProj p (m + 1)) K
      rw [pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure hp
        (by omega : 1 ≤ m + 1) K] at hKs_le
      obtain ⟨e, he⟩ := exists_pow_eq_chermakDelgadoMeasure hp K
      have h1_le : 1 ≤ delta K := one_le_delta hp (by omega : 1 ≤ m + 1) K
      have h_le3 : delta K ≤ 3 := delta_le_three K
      interval_cases hd : delta K
      · have hle' : p ^ 2 * K.chermakDelgadoMeasure ≤ p ^ 2 * p ^ (4 * (m + 1)) := by
          calc p ^ 2 * K.chermakDelgadoMeasure
              = p ^ (3 - 1) * K.chermakDelgadoMeasure := rfl
            _ ≤ p ^ (4 * (m + 1) + 2) := hKs_le
            _ = p ^ 2 * p ^ (4 * (m + 1)) := by ring
        exact Nat.le_of_mul_le_mul_left hle' (pow_pos hp.pos 2)
      · have hpow_le : p ^ (e + 1) ≤ p ^ (4 * (m + 1) + 2) := by
          calc p ^ (e + 1) = p ^ (3 - 2) * p ^ e := by ring
            _ = p ^ (3 - 2) * K.chermakDelgadoMeasure := by rw [he]
            _ ≤ p ^ (4 * (m + 1) + 2) := hKs_le
        have he_le : e ≤ 4 * (m + 1) + 1 := by
          have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
          omega
        by_cases he0 : e ≤ 4 * (m + 1)
        · rw [he]
          exact Nat.pow_le_pow_right hp.pos he0
        · have he_eq : e = 4 * (m + 1) + 1 := by omega
          have hK_pseudo : K.IsPseudoChermakDelgado (heisenbergProj p (m + 1)) := by
            rw [Subgroup.isPseudoChermakDelgado_iff,
              pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure hp
                (by omega : 1 ≤ m + 1) K,
              hd, he, he_eq, hmaxP]
            ring
          obtain ⟨H, _, hKH⟩ :=
            (isPseudoChermakDelgado_heisenbergProj_iff_exists_comap hp K).mp hK_pseudo
          obtain ⟨I, hI⟩ := exists_isInjectiveSetForSubgroup hp K
          have hI2 : I.ncard = 2 :=
            injectiveSet_comap_heisenbergProj_ncard hp (by omega : 1 ≤ m + 1) H (hKH ▸ hI)
          have hdelta1 : delta K = 1 := by
            rw [delta_eq_three_sub_ncard hp (by omega : 1 ≤ m + 1) hI, hI2]
          omega
      · obtain ⟨S, hS⟩ := exists_specialGenSet hp K
        obtain ⟨I, hI⟩ := exists_isInjectiveSet hp S
        have hI_le2 : I.ncard ≤ 2 := hI.1.2.1
        have hdelta_eq : delta K = 3 - I.ncard :=
          delta_eq_three_sub_ncard hp (by omega : 1 ≤ m + 1) ⟨S, hS, hI⟩
        have hI_card0 : I.ncard = 0 := by omega
        have hI0 : I = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hI_card0
        have hKZ : K ≤ center (ModHeisenberg (p ^ (m + 1))) :=
          (le_center_iff_injectiveSet_eq_empty hp hS hI).mpr hI0
        have hK_le : Nat.card K ≤ p ^ (m + 1) := by
          calc Nat.card K ≤ Nat.card ↥(center (ModHeisenberg (p ^ (m + 1)))) :=
                Nat.card_le_card_of_injective (Subgroup.inclusion hKZ)
                  (Subgroup.inclusion_injective hKZ)
            _ = p ^ (m + 1) := card_center_modHeisenberg_pow hp (m + 1)
        have hC_le : Nat.card ↥(centralizer (K : Set (ModHeisenberg (p ^ (m + 1))))) ≤
            p ^ (3 * (m + 1)) := by
          rw [show p ^ (3 * (m + 1)) = (p ^ (m + 1)) ^ 3 by ring, ← card_modHeisenberg]
          exact Nat.card_le_card_of_injective (centralizer _).subtype Subtype.val_injective
        rw [Subgroup.chermakDelgadoMeasure_def]
        calc Nat.card K * Nat.card ↥(centralizer (K : Set (ModHeisenberg (p ^ (m + 1)))))
            ≤ p ^ (m + 1) * p ^ (3 * (m + 1)) := Nat.mul_le_mul hK_le hC_le
          _ = p ^ (4 * (m + 1)) := by ring

/-- **Theorem `MAIN` (all `n : ℕ`)**: `m*(ℋ(p^n)) = p^{4n}` for every prime `p` and `n : ℕ`. -/
theorem maxChermakDelgadoMeasure_modHeisenberg_pow_all {p : ℕ} (hp : p.Prime) (n : ℕ) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ n)) = p ^ (4 * n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have : Finite (ModHeisenberg (p ^ 0)) := modHeisenberg_finite (pow_pos hp.pos 0)
    have : Subsingleton (ModHeisenberg (p ^ 0)) := by
      rw [pow_zero]
      exact ⟨fun a b ↦ HeisenbergGroup.ext (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    have hcard : Nat.card (ModHeisenberg (p ^ 0)) = 1 := Nat.card_unique
    have hle := Group.maxChermakDelgadoMeasure_le_sq (ModHeisenberg (p ^ 0))
    have hge := Group.maxChermakDelgadoMeasure_pos (ModHeisenberg (p ^ 0))
    rw [hcard, one_pow] at hle
    change Group.maxChermakDelgadoMeasure (ModHeisenberg (p ^ 0)) = p ^ (4 * 0)
    trans 1
    · omega
    · simp
  · exact maxChermakDelgadoMeasure_modHeisenberg_pow hp (Nat.one_le_iff_ne_zero.mpr hn0)

/-- Maximum pseudo Chermak–Delgado measure of `ℋ(p^n)` relative to `heisenbergProj p n`:
`m_s*(ℋ(p^n)) = p^{4n + 2}` for every prime `p` and `n ≥ 1`. -/
theorem maxPseudoChermakDelgadoMeasure_heisenbergProj {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    Group.maxPseudoChermakDelgadoMeasure (heisenbergProj p n) = p ^ (4 * n + 2) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
  change Group.maxPseudoChermakDelgadoMeasure (heisenbergProj p n) = p ^ (4 * n + 2)
  rw [maxPseudoChermakDelgadoMeasure_eq_of_heisenbergProj hp hn,
    maxChermakDelgadoMeasure_modHeisenberg_pow_all hp (n - 1), ← pow_add]
  congr 1
  omega

/-- **Corollary (`𝒫𝒞𝒟(ℋ(p^n)) ⊆ 𝒞𝒟(ℋ(p^n))`)**: for every prime `p`, `n ≥ 1`, and
`K ≤ ℋ(p^n)`, every pseudo Chermak–Delgado subgroup relative to `heisenbergProj p n` is a
Chermak–Delgado subgroup. -/
theorem isChermakDelgado_of_isPseudoChermakDelgado_heisenbergProj {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) {K : Subgroup (ModHeisenberg (p ^ n))}
    (hK : have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
      K.IsPseudoChermakDelgado (heisenbergProj p n)) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    K.IsChermakDelgado := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
  obtain ⟨H, hH, rfl⟩ := (isPseudoChermakDelgado_heisenbergProj_iff_exists_comap hp K).mp hK
  rw [Subgroup.isChermakDelgado_iff, chermakDelgadoMeasure_comap_heisenbergProj hp hn H,
    Subgroup.isChermakDelgado_iff.mp hH,
    maxChermakDelgadoMeasure_modHeisenberg_pow_all hp (n - 1),
    maxChermakDelgadoMeasure_modHeisenberg_pow hp hn, ← pow_add]
  congr 1
  omega

/-- For every prime `p` and `n : ℕ`, `⊤ ≤ ℋ(p^n)` is a Chermak–Delgado subgroup. -/
theorem top_isChermakDelgado_modHeisenberg_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (⊤ : Subgroup (ModHeisenberg (p ^ n))).IsChermakDelgado := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_top, card_modHeisenberg,
    card_center_modHeisenberg_pow hp n, maxChermakDelgadoMeasure_modHeisenberg_pow_all hp n]
  ring

/-- For every prime `p` and `n : ℕ`, `Z(ℋ(p^n))` is a Chermak–Delgado subgroup. -/
theorem center_isChermakDelgado_modHeisenberg_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (center (ModHeisenberg (p ^ n))).IsChermakDelgado := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  have hcent : centralizer (center (ModHeisenberg (p ^ n)) : Set (ModHeisenberg (p ^ n))) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.mpr le_rfl
  rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_def, hcent,
    Subgroup.card_top, card_modHeisenberg, card_center_modHeisenberg_pow hp n,
    maxChermakDelgadoMeasure_modHeisenberg_pow_all hp n]
  ring

/-- For every prime `p` and `n : ℕ`, `⊤ ≤ ℋ(p^n)` is a pseudo Chermak–Delgado subgroup relative
to `heisenbergProj p n`. -/
theorem top_isPseudoChermakDelgado_heisenbergProj {p n : ℕ} (hp : p.Prime) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (⊤ : Subgroup (ModHeisenberg (p ^ n))).IsPseudoChermakDelgado (heisenbergProj p n) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  have : Finite (ModHeisenberg (p ^ (n - 1))) := modHeisenberg_finite (pow_pos hp.pos (n - 1))
  exact (isPseudoChermakDelgado_heisenbergProj_iff_exists_comap hp ⊤).mpr
    ⟨⊤, top_isChermakDelgado_modHeisenberg_pow hp (n - 1), (Subgroup.comap_top _).symm⟩

/-- Strict separation `𝒫𝒞𝒟(ℋ(p^n)) ⊊ 𝒞𝒟(ℋ(p^n))` for every prime `p` and `n ≥ 1`:
`Z(ℋ(p^n))` is Chermak–Delgado but not pseudo Chermak–Delgado relative to `heisenbergProj p n`. -/
theorem center_isChermakDelgado_and_not_isPseudoChermakDelgado_modHeisenberg_pow {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) :
    have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
    (center (ModHeisenberg (p ^ n))).IsChermakDelgado ∧
      ¬ (center (ModHeisenberg (p ^ n))).IsPseudoChermakDelgado (heisenbergProj p n) := by
  have : Finite (ModHeisenberg (p ^ n)) := modHeisenberg_finite (pow_pos hp.pos n)
  refine ⟨center_isChermakDelgado_modHeisenberg_pow hp n, fun hP ↦ ?_⟩
  rw [Subgroup.isPseudoChermakDelgado_iff, maxPseudoChermakDelgadoMeasure_heisenbergProj hp hn,
    Subgroup.pseudoChermakDelgadoMeasure_def, card_center_modHeisenberg_pow hp n] at hP
  have hP_le : Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
      (center (ModHeisenberg (p ^ n)) : Set (ModHeisenberg (p ^ n)))) ≤ p ^ (3 * n) := by
    rw [show p ^ (3 * n) = (p ^ n) ^ 3 by ring, ← card_modHeisenberg]
    exact Nat.card_le_card_of_injective (Subgroup.pseudocentralizer _ _).subtype
      Subtype.val_injective
  have hlt : p ^ n * Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
      (center (ModHeisenberg (p ^ n)) : Set (ModHeisenberg (p ^ n)))) < p ^ (4 * n + 2) := by
    calc p ^ n * Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
          (center (ModHeisenberg (p ^ n)) : Set (ModHeisenberg (p ^ n))))
        ≤ p ^ n * p ^ (3 * n) := Nat.mul_le_mul_left _ hP_le
      _ = p ^ (4 * n) := by rw [← pow_add]; congr 1; omega
      _ < p ^ (4 * n + 2) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact hlt.ne hP

/-- **Remark (`S₃` witness via `Equiv.Perm.sign`)**:
`⊤ ≤ Sym (Fin 3)` belongs to `𝒫𝒞𝒟_{sign}(S₃)` whereas `⊤ ∉ 𝒞𝒟(S₃)`. -/
theorem perm_fin_three_pseudoChermakDelgado_not_subset_chermakDelgado :
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsPseudoChermakDelgado
        (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ∧
      ¬ (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsChermakDelgado :=
  Subgroup.isPseudoChermakDelgado_top_and_not_isChermakDelgado_perm_fin_three_sign

/-- Multiplicative isomorphism `ℤˣ ≃* Multiplicative (ZMod 2)`. -/
def unitsIntMulEquivMultiplicativeZModTwo : ℤˣ ≃* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd (1 : ZMod 2)
  invFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  left_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv x := by
    have h2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases h2 (Multiplicative.toAdd x) with h0 | h1
    · have hx : x = Multiplicative.ofAdd (0 : ZMod 2) := Multiplicative.toAdd.injective h0
      rw [hx]
      rfl
    · have hx : x = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
      rw [hx]
      decide
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

theorem unitsIntMulEquivMultiplicativeZModTwo_def :
    unitsIntMulEquivMultiplicativeZModTwo =
      { toFun := fun u ↦
          if u = 1 then Multiplicative.ofAdd (0 : ZMod 2) else Multiplicative.ofAdd (1 : ZMod 2)
        invFun := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else -1
        left_inv := unitsIntMulEquivMultiplicativeZModTwo.left_inv
        right_inv := unitsIntMulEquivMultiplicativeZModTwo.right_inv
        map_mul' := unitsIntMulEquivMultiplicativeZModTwo.map_mul' } := rfl

/-- Exact short exact sequence `1 → A₃ → S₃ → ℤ/2ℤ → 1` (`GroupExtension` on
`Equiv.Perm (Fin 3)`). -/
def permFinThreeExtension :
    GroupExtension (alternatingGroup (Fin 3)) (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2)) where
  inl := (alternatingGroup (Fin 3)).subtype
  rightHom := unitsIntMulEquivMultiplicativeZModTwo.toMonoidHom.comp Equiv.Perm.sign
  inl_injective := Subgroup.subtype_injective _
  range_inl_eq_ker_rightHom := by
    rw [Subgroup.range_subtype, MonoidHom.ker_comp_of_injective _ _
      unitsIntMulEquivMultiplicativeZModTwo.injective]
    ext σ
    simp [MonoidHom.mem_ker, Equiv.Perm.mem_alternatingGroup]
  rightHom_surjective := unitsIntMulEquivMultiplicativeZModTwo.surjective.comp fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩

theorem permFinThreeExtension_inl :
    permFinThreeExtension.inl = (alternatingGroup (Fin 3)).subtype := rfl

theorem permFinThreeExtension_rightHom :
    permFinThreeExtension.rightHom =
      unitsIntMulEquivMultiplicativeZModTwo.toMonoidHom.comp Equiv.Perm.sign := rfl

theorem permFinThreeExtension_def :
    permFinThreeExtension =
      ⟨(alternatingGroup (Fin 3)).subtype,
        unitsIntMulEquivMultiplicativeZModTwo.toMonoidHom.comp Equiv.Perm.sign,
        permFinThreeExtension.inl_injective,
        permFinThreeExtension.range_inl_eq_ker_rightHom,
        permFinThreeExtension.rightHom_surjective⟩ := rfl

/-- Classification of `𝒫𝒞𝒟(S₃)` relative to `permFinThreeExtension`: `H` is pseudo
Chermak–Delgado iff `H = ⊤`. -/
theorem permFinThreeExtension_isPseudoChermakDelgado_iff
    (H : Subgroup (Equiv.Perm (Fin 3))) :
    H.IsPseudoChermakDelgado permFinThreeExtension.rightHom ↔ H = ⊤ := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hmeas : ∀ K : Subgroup (Equiv.Perm (Fin 3)),
      K.pseudoChermakDelgadoMeasure permFinThreeExtension.rightHom = Nat.card K * 6 := fun K ↦ by
    rw [Subgroup.pseudoChermakDelgadoMeasure_def,
      Subgroup.pseudocentralizer_eq_top_of_isMulCommutative, Subgroup.card_top, hcardS3]
  have hmax : Group.maxPseudoChermakDelgadoMeasure permFinThreeExtension.rightHom = 36 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨K, hK⟩ := Group.exists_pseudoChermakDelgadoMeasure_eq_max
        permFinThreeExtension.rightHom
      rw [← hK, hmeas K]
      exact Nat.mul_le_mul_right 6
        (hcardS3 ▸ Nat.card_le_card_of_injective K.subtype Subtype.val_injective)
    · have htop : (⊤ : Subgroup (Equiv.Perm (Fin 3))).pseudoChermakDelgadoMeasure
          permFinThreeExtension.rightHom = 36 := by
        rw [hmeas ⊤, Subgroup.card_top, hcardS3]
      exact htop ▸ Group.pseudoChermakDelgadoMeasure_le_max permFinThreeExtension.rightHom ⊤
  rw [Subgroup.isPseudoChermakDelgado_iff, hmax, hmeas H]
  constructor
  · intro h6
    have hcardH : Nat.card H = 6 := by omega
    by_contra hne
    have hlt := natCard_lt_of_lt_top_local (lt_of_le_of_ne le_top hne)
    rw [hcardS3, hcardH] at hlt
    omega
  · rintro rfl
    rw [Subgroup.card_top, hcardS3]

private lemma center_perm_fin_three_eq_bot :
    center (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_center_iff] at hg
  rw [Subgroup.mem_bot]
  revert g hg
  decide

private lemma natCard_alternatingGroup_fin_three :
    Nat.card ↥(alternatingGroup (Fin 3)) = 3 := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hcardZ2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hmul := permFinThreeExtension.natCard_subgroup_eq_mul ⊤
  have hmap : (⊤ : Subgroup (Equiv.Perm (Fin 3))).map permFinThreeExtension.rightHom = ⊤ :=
    Subgroup.map_top_of_surjective _ permFinThreeExtension.rightHom_surjective
  have hker :
      (⊤ ⊓ permFinThreeExtension.rightHom.ker).comap permFinThreeExtension.inl = ⊤ := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_comap, Subgroup.mem_inf, Subgroup.mem_top, true_and, iff_true]
    rw [← permFinThreeExtension.range_inl_eq_ker_rightHom]
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [Subgroup.card_top, hcardS3, hmap, hker, Subgroup.card_top, Subgroup.card_top,
    hcardZ2] at hmul
  omega

private lemma chermakDelgadoMeasure_alternatingGroup_fin_three :
    (alternatingGroup (Fin 3)).chermakDelgadoMeasure = 9 := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hcomm : ∀ a b : Equiv.Perm (Fin 3),
      Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by
    decide
  have hle : alternatingGroup (Fin 3) ≤
      centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) := by
    intro a ha b hb
    rw [Equiv.Perm.mem_alternatingGroup] at ha
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hb
    exact hcomm b a hb ha
  have hlt : centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hsub : alternatingGroup (Fin 3) ≤ center (Equiv.Perm (Fin 3)) :=
      Subgroup.centralizer_eq_top_iff_subset.mp htop
    rw [center_perm_fin_three_eq_bot] at hsub
    have hcard_le : Nat.card ↥(alternatingGroup (Fin 3)) ≤ 1 := by
      have h := Nat.card_le_card_of_injective (Subgroup.inclusion hsub)
        (Subgroup.inclusion_injective hsub)
      simpa using h
    rw [natCard_alternatingGroup_fin_three] at hcard_le
    omega
  have hC_lt :
      Nat.card ↥(centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3)))) < 6 :=
    hcardS3 ▸ natCard_lt_of_lt_top_local hlt
  have hC_dvd :
      Nat.card ↥(centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3)))) ∣ 6 := by
    rw [← hcardS3]
    exact Subgroup.card_subgroup_dvd_card _
  have h3_dvd :
      3 ∣ Nat.card ↥(centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3)))) := by
    calc 3 = Nat.card ↥(alternatingGroup (Fin 3)) := natCard_alternatingGroup_fin_three.symm
      _ = Nat.card ↥((alternatingGroup (Fin 3)).subgroupOf
            (centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))))) :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).symm
      _ ∣ Nat.card ↥(centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3)))) :=
          Subgroup.card_subgroup_dvd_card _
  have hC_eq :
      Nat.card ↥(centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3)))) = 3 := by
    obtain ⟨k, hk⟩ := h3_dvd
    rw [hk] at hC_lt hC_dvd
    have hpos : 0 < 3 * k := by
      rw [← hk]; exact Nat.card_pos
    have hk_eq : k = 1 := by omega
    omega
  rw [Subgroup.chermakDelgadoMeasure_def, natCard_alternatingGroup_fin_three, hC_eq]

private lemma eq_alternatingGroup_of_natCard_eq_three
    {H : Subgroup (Equiv.Perm (Fin 3))} (hcard : Nat.card H = 3) :
    H = alternatingGroup (Fin 3) := by
  have hle : H ≤ alternatingGroup (Fin 3) := by
    intro σ hσ
    rw [Equiv.Perm.mem_alternatingGroup]
    have : Fintype ↥H := Fintype.ofFinite ↥H
    have hpow : (⟨σ, hσ⟩ : ↥H) ^ Fintype.card ↥H = 1 := pow_card_eq_one
    have hpow' : σ ^ 3 = 1 := by
      have hval := congrArg Subtype.val hpow
      simpa [← Nat.card_eq_fintype_card, hcard] using hval
    have hsign : (Equiv.Perm.sign σ) ^ 3 = 1 := by
      rw [← map_pow, hpow', map_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · exact h1
    · rw [h1] at hsign
      exact absurd hsign (by decide)
  by_contra hne
  have hlt : H < alternatingGroup (Fin 3) := lt_of_le_of_ne hle hne
  have hsub_lt : H.subgroupOf (alternatingGroup (Fin 3)) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hlt.ne
    exact le_antisymm hle fun x hx ↦ by
      have := htop ▸ Subgroup.mem_top (⟨x, hx⟩ : ↥(alternatingGroup (Fin 3)))
      exact this
  have hcard_lt := natCard_lt_of_lt_top_local hsub_lt
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hcard,
    natCard_alternatingGroup_fin_three] at hcard_lt
  omega

private lemma chermakDelgadoMeasure_perm_fin_three_le_nine
    (H : Subgroup (Equiv.Perm (Fin 3))) :
    H.chermakDelgadoMeasure ≤ 9 ∧
      (H.chermakDelgadoMeasure = 9 → H = alternatingGroup (Fin 3)) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have hdvd : Nat.card H ∣ 6 := by
    rw [← hcardS3]; exact Subgroup.card_subgroup_dvd_card H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle6 : Nat.card H ≤ 6 := Nat.le_of_dvd (by omega) hdvd
  have hC_le6 : Nat.card ↥(centralizer (H : Set (Equiv.Perm (Fin 3)))) ≤ 6 := by
    rw [← hcardS3]
    exact Nat.card_le_card_of_injective (centralizer _).subtype Subtype.val_injective
  interval_cases hc : Nat.card H
  · rw [Subgroup.chermakDelgadoMeasure_def, hc]
    exact ⟨by omega, fun h ↦ by omega⟩
  · have hC_lt : centralizer (H : Set (Equiv.Perm (Fin 3))) < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ ?_
      have hsub := Subgroup.centralizer_eq_top_iff_subset.mp htop
      rw [center_perm_fin_three_eq_bot] at hsub
      have h1 : Nat.card H ≤ 1 := by
        simpa using Nat.card_le_card_of_injective (Subgroup.inclusion hsub)
          (Subgroup.inclusion_injective hsub)
      omega
    have hC_lt6 : Nat.card ↥(centralizer (H : Set (Equiv.Perm (Fin 3)))) < 6 :=
      hcardS3 ▸ natCard_lt_of_lt_top_local hC_lt
    have hC_dvd : Nat.card ↥(centralizer (H : Set (Equiv.Perm (Fin 3)))) ∣ 6 := by
      rw [← hcardS3]; exact Subgroup.card_subgroup_dvd_card _
    have hC_pos : 0 < Nat.card ↥(centralizer (H : Set (Equiv.Perm (Fin 3)))) := Nat.card_pos
    have hC_le3 : Nat.card ↥(centralizer (H : Set (Equiv.Perm (Fin 3)))) ≤ 3 := by
      have hne4 : Nat.card ↥(centralizer (H : Set (Equiv.Perm (Fin 3)))) ≠ 4 := by
        intro h4; rw [h4] at hC_dvd; revert hC_dvd; decide
      have hne5 : Nat.card ↥(centralizer (H : Set (Equiv.Perm (Fin 3)))) ≠ 5 := by
        intro h5; rw [h5] at hC_dvd; revert hC_dvd; decide
      omega
    rw [Subgroup.chermakDelgadoMeasure_def, hc]
    exact ⟨by omega, fun h ↦ by omega⟩
  · have hA := eq_alternatingGroup_of_natCard_eq_three hc
    rw [hA, chermakDelgadoMeasure_alternatingGroup_fin_three]
    exact ⟨le_rfl, fun _ ↦ rfl⟩
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · have htop : H = ⊤ := by
      by_contra hne
      have hlt := natCard_lt_of_lt_top_local (lt_of_le_of_ne le_top hne)
      rw [hcardS3, hc] at hlt
      omega
    have hC1 : centralizer (H : Set (Equiv.Perm (Fin 3))) = ⊥ := by
      rw [htop]
      ext g
      rw [Subgroup.mem_centralizer_iff, Subgroup.mem_bot]
      simp only [Subgroup.coe_top, Set.mem_univ, forall_const]
      revert g
      decide
    rw [Subgroup.chermakDelgadoMeasure_def, hc, hC1, Subgroup.card_bot]
    exact ⟨by omega, fun h ↦ by omega⟩

/-- **Remark (`S₃` extension witness)**: in `1 → A₃ → S₃ → ℤ/2ℤ → 1`, `m*(S₃) = 9`,
`𝒞𝒟(S₃) = {A₃}`, `𝒫𝒞𝒟(S₃) = {S₃}`, and `⊤ ∈ 𝒫𝒞𝒟(S₃) \ 𝒞𝒟(S₃)`. -/
theorem permFinThreeExtension_chermakDelgado_and_pseudo_witness :
    Group.maxChermakDelgadoMeasure (Equiv.Perm (Fin 3)) = 9 ∧
      (alternatingGroup (Fin 3)).IsChermakDelgado ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), H.IsChermakDelgado ↔ H = alternatingGroup (Fin 3)) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)),
        H.IsPseudoChermakDelgado permFinThreeExtension.rightHom ↔ H = ⊤) ∧
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))).IsPseudoChermakDelgado permFinThreeExtension.rightHom ∧
        ¬ (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsChermakDelgado) := by
  have hmax : Group.maxChermakDelgadoMeasure (Equiv.Perm (Fin 3)) = 9 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨K, hK⟩ := Group.exists_chermakDelgadoMeasure_eq_max (Equiv.Perm (Fin 3))
      rw [← hK]
      exact (chermakDelgadoMeasure_perm_fin_three_le_nine K).1
    · exact chermakDelgadoMeasure_alternatingGroup_fin_three ▸
        Group.chermakDelgadoMeasure_le_max (alternatingGroup (Fin 3))
  refine ⟨hmax, Subgroup.isChermakDelgado_iff.mpr
      (chermakDelgadoMeasure_alternatingGroup_fin_three.trans hmax.symm),
    fun H ↦ ?_, permFinThreeExtension_isPseudoChermakDelgado_iff,
    (permFinThreeExtension_isPseudoChermakDelgado_iff ⊤).mpr rfl, fun htop ↦ ?_⟩
  · rw [Subgroup.isChermakDelgado_iff, hmax]
    exact ⟨(chermakDelgadoMeasure_perm_fin_three_le_nine H).2,
      fun h ↦ h ▸ chermakDelgadoMeasure_alternatingGroup_fin_three⟩
  · have h9 := Subgroup.isChermakDelgado_iff.mp htop
    rw [hmax] at h9
    have hne := (chermakDelgadoMeasure_perm_fin_three_le_nine ⊤).2 h9
    have hcard : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) =
        Nat.card ↥(alternatingGroup (Fin 3)) := by rw [hne]
    rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin,
      natCard_alternatingGroup_fin_three] at hcard
    exact absurd hcard (by decide)

end Section8MainTheorem

section NonVacuityChecks

private lemma zmodPartK_mod4_one : zmodPartK (1 : ZMod (2 ^ 2)) = 0 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hk_lt := zmodPartK_lt hp2 (by decide : (1 : ZMod (2 ^ 2)) ≠ 0)
  by_contra hne
  have hge : 1 ≤ zmodPartK (1 : ZMod (2 ^ 2)) := by omega
  have hfac := zmod_factored hp2 (1 : ZMod (2 ^ 2))
  have hval : (1 : ZMod (2 ^ 2)).val =
      ((zmodPartR (1 : ZMod (2 ^ 2)) : ZMod (2 ^ 2)) *
        ((2 : ℕ) : ZMod (2 ^ 2)) ^ zmodPartK (1 : ZMod (2 ^ 2))).val :=
    congrArg ZMod.val hfac
  have h1 : (1 : ZMod (2 ^ 2)).val = 1 := by decide
  rw [h1, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast] at hval
  have h2 : 2 ∣ zmodPartR (1 : ZMod (2 ^ 2)) * 2 ^ zmodPartK (1 : ZMod (2 ^ 2)) :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have hdvd1 : 2 ∣ 1 := by
    rw [hval]
    exact (Nat.dvd_mod_iff (by norm_num : 2 ∣ 2 ^ 2)).mpr h2
  exact absurd hdvd1 (by decide)

/-- Benchmark values of **Theorem `MAIN`** and maximum pseudo measure on `ModHeisenberg (2 ^ 2)`
(`m* = 256`, `m_s* = 1024`) and `ModHeisenberg (3 ^ 2)` (`m* = 6561`, `m_s* = 59049`). -/
theorem benchmark_maxChermakDelgadoMeasure_small_examples :
    (have : Finite (ModHeisenberg (2 ^ 2)) := modHeisenberg_finite (by norm_num);
      Group.maxChermakDelgadoMeasure (ModHeisenberg (2 ^ 2)) = 256 ∧
        Group.maxPseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 1024) ∧
      (have : Finite (ModHeisenberg (3 ^ 2)) := modHeisenberg_finite (by norm_num);
        Group.maxChermakDelgadoMeasure (ModHeisenberg (3 ^ 2)) = 6561 ∧
          Group.maxPseudoChermakDelgadoMeasure (heisenbergProj 3 2) = 59049) := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : Finite (ModHeisenberg (2 ^ 2)) := modHeisenberg_finite (by norm_num)
    change Group.maxChermakDelgadoMeasure (ModHeisenberg (2 ^ 2)) = 256
    simpa only [show 2 ^ (4 * 2) = 256 by norm_num] using
      maxChermakDelgadoMeasure_modHeisenberg_pow hp2 (by omega : 1 ≤ 2)
  · have : Finite (ModHeisenberg (2 ^ 2)) := modHeisenberg_finite (by norm_num)
    change Group.maxPseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 1024
    simpa only [show 2 ^ (4 * 2 + 2) = 1024 by norm_num] using
      maxPseudoChermakDelgadoMeasure_heisenbergProj hp2 (by omega : 1 ≤ 2)
  · have : Finite (ModHeisenberg (3 ^ 2)) := modHeisenberg_finite (by norm_num)
    change Group.maxChermakDelgadoMeasure (ModHeisenberg (3 ^ 2)) = 6561
    simpa only [show 3 ^ (4 * 2) = 6561 by norm_num] using
      maxChermakDelgadoMeasure_modHeisenberg_pow hp3 (by omega : 1 ≤ 2)
  · have : Finite (ModHeisenberg (3 ^ 2)) := modHeisenberg_finite (by norm_num)
    change Group.maxPseudoChermakDelgadoMeasure (heisenbergProj 3 2) = 59049
    simpa only [show 3 ^ (4 * 2 + 2) = 59049 by norm_num] using
      maxPseudoChermakDelgadoMeasure_heisenbergProj hp3 (by omega : 1 ≤ 2)

/-- Non-vacuity witness in `ModHeisenberg (2 ^ 2)` attaining `δ = 3`:
`H₀ = center (ModHeisenberg 4)` with special generating set `(H₀ : Set _)` and injective set `∅`
satisfies `IsSpecialGenSet`, `IsInjectiveSet`, `δ(H₀) = 3`, `|C(H₀)| = 64 = 2³ * |C(q(H₀))|`,
`m(H₀) = 256` (`H₀ ∈ 𝒞𝒟`), and `m_s(H₀) = 256 < 1024` (`H₀ ∉ 𝒫𝒞𝒟`). -/
theorem nonvacuity_witness_delta_three_mod4 :
    let H₀ : Subgroup (ModHeisenberg (2 ^ 2)) := center (ModHeisenberg (2 ^ 2))
    let S₀ : Set (ModHeisenberg (2 ^ 2)) := (H₀ : Set (ModHeisenberg (2 ^ 2)))
    let I₀ : Set (ModHeisenberg (2 ^ 2)) := ∅
    have : Finite (ModHeisenberg (2 ^ 2)) := modHeisenberg_finite (by norm_num)
    IsSpecialGenSet H₀ S₀ ∧
      IsInjectiveSet S₀ I₀ ∧
      I₀.ncard = 0 ∧
      delta H₀ = 3 ∧
      Nat.card ↥(centralizer (H₀ : Set (ModHeisenberg (2 ^ 2)))) = 64 ∧
      Nat.card ↥(centralizer (H₀.map (heisenbergProj 2 2) : Set (ModHeisenberg (2 ^ 1)))) = 8 ∧
      H₀.chermakDelgadoMeasure = 256 ∧
      H₀.pseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 256 ∧
      H₀.IsChermakDelgado ∧
      ¬ H₀.IsPseudoChermakDelgado (heisenbergProj 2 2) := by
  intro H₀ S₀ I₀
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hnc0 : nonCentral S₀ = ∅ := by
    ext x
    simp only [mem_nonCentral_iff, S₀, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false,
      not_and, not_not]
    exact id
  have hS0 : IsSpecialGenSet H₀ S₀ := ⟨Subgroup.closure_eq H₀, Or.inl hnc0⟩
  have hI0 : IsInjectiveSet S₀ I₀ := by
    refine ⟨⟨Set.empty_subset _, by simp [I₀], fun h ↦ absurd h (by simp [hnc0]),
      fun h ↦ by simp [I₀] at h⟩, fun J hJ ↦ ?_⟩
    have hJ0 : J = ∅ := Set.subset_empty_iff.mp (hnc0 ▸ hJ.1)
    simp [I₀, hJ0]
  have hdelta : delta H₀ = 3 := by
    rw [delta_eq_three_sub_ncard hp2 (by omega : 1 ≤ 2) ⟨S₀, hS0, hI0⟩]
    simp [I₀]
  have hC0 : Nat.card ↥(centralizer (H₀ : Set (ModHeisenberg (2 ^ 2)))) = 64 := by
    have hcent : centralizer (H₀ : Set (ModHeisenberg (2 ^ 2))) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr le_rfl
    rw [hcent, Subgroup.card_top, card_modHeisenberg]
    norm_num
  have hCq : Nat.card ↥(centralizer (H₀.map (heisenbergProj 2 2) :
      Set (ModHeisenberg (2 ^ 1)))) = 8 := by
    have hmul := card_centralizer_eq_pow_delta_mul hp2 (by omega : 1 ≤ 2) H₀
    rw [hC0, hdelta] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2 ^ 3)
      (hmul.symm.trans (by norm_num : 64 = 2 ^ 3 * 8))
  have hm0 : H₀.chermakDelgadoMeasure = 256 := by
    rw [Subgroup.chermakDelgadoMeasure_def, card_center_modHeisenberg_pow hp2 2, hC0]
    norm_num
  have hms0 : H₀.pseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 256 := by
    rw [pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure hp2 (by omega : 1 ≤ 2) H₀,
      hdelta, hm0]
    norm_num
  have hsep := center_isChermakDelgado_and_not_isPseudoChermakDelgado_modHeisenberg_pow
    hp2 (by omega : 1 ≤ 2)
  exact ⟨hS0, hI0, by simp [I₀], hdelta, hC0, hCq, hm0, hms0, hsep.1, hsep.2⟩

/-- Non-vacuity witness in `ModHeisenberg (2 ^ 2)` attaining `δ = 2`:
`H₁ = Subgroup.closure {mkVec 1 0 0}` with `S₁ = I₁ = {mkVec 1 0 0}` satisfies `IsSpecialGenSet`,
`IsInjectiveSet`, `|I₁| = 1`, `δ(H₁) = 2`, `|C(H₁)| = 16 = 2² * |C(q(H₁))|`, `m(H₁) = 64`, and
`m_s(H₁) = 128 = 2¹ * m(H₁)`. -/
theorem nonvacuity_witness_delta_two_mod4 :
    let h₁ : ModHeisenberg (2 ^ 2) := mkVec 1 0 0
    let H₁ : Subgroup (ModHeisenberg (2 ^ 2)) := Subgroup.closure {h₁}
    let S₁ : Set (ModHeisenberg (2 ^ 2)) := {h₁}
    let I₁ : Set (ModHeisenberg (2 ^ 2)) := {h₁}
    IsSpecialGenSet H₁ S₁ ∧
      IsInjectiveSet S₁ I₁ ∧
      I₁.ncard = 1 ∧
      delta H₁ = 2 ∧
      Nat.card H₁ = 4 ∧
      Nat.card ↥(centralizer (H₁ : Set (ModHeisenberg (2 ^ 2)))) = 16 ∧
      Nat.card ↥(centralizer (H₁.map (heisenbergProj 2 2) : Set (ModHeisenberg (2 ^ 1)))) = 4 ∧
      H₁.chermakDelgadoMeasure = 64 ∧
      H₁.pseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 128 := by
  intro h₁ H₁ S₁ I₁
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hh₁_nc : h₁ ∉ center (ModHeisenberg (2 ^ 2)) := by
    rw [mem_center_iff]
    decide
  have hnc_eq : nonCentral S₁ = {h₁} := by
    ext x
    simp only [mem_nonCentral_iff, S₁, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    exact hh₁_nc
  have hnu_eq : nuElt h₁ = nuSet (nonCentral S₁) := by
    rw [hnc_eq, ← Set.union_self {h₁}, Set.singleton_union, nuSet_pair_eq_min, min_self]
  have hS1 : IsSpecialGenSet H₁ S₁ := by
    refine ⟨rfl, Or.inr ⟨h₁, by simp [hnc_eq], hnu_eq, fun h₂ hh₂ h21 _ _ ↦ ?_⟩⟩
    rw [hnc_eq, Set.mem_singleton_iff] at hh₂
    exact absurd hh₂ h21
  have hI1 : IsInjectiveSet S₁ I₁ := by
    refine ⟨⟨by rw [hnc_eq], by simp [I₁], fun _ ↦ ⟨by rw [hnc_eq], ⟨h₁, by simp [hnc_eq], hnu_eq⟩⟩,
      fun h2 ↦ by simp [I₁] at h2⟩, fun J hJ ↦ ?_⟩
    exact (Set.ncard_le_ncard (hnc_eq ▸ hJ.1) (Set.toFinite _)).trans_eq (by simp [I₁])
  have hdelta : delta H₁ = 2 := by
    rw [delta_eq_three_sub_ncard hp2 (by omega : 1 ≤ 2) ⟨S₁, hS1, hI1⟩]
    simp [I₁]
  have hmem_H1 : ∀ g : ModHeisenberg (2 ^ 2), g ∈ H₁ ↔ g.y = 0 ∧ g.z = 0 := by
    intro g
    constructor
    · intro hg
      let K : Subgroup (ModHeisenberg (2 ^ 2)) :=
        { carrier := {x : ModHeisenberg (2 ^ 2) | x.y = 0 ∧ x.z = 0}
          one_mem' := ⟨rfl, rfl⟩
          mul_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, HeisenbergGroup.mul_y, HeisenbergGroup.mul_z] at ha hb ⊢
            exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.1, hb.2]⟩
          inv_mem' := fun ha ↦ by
            simp only [Set.mem_ofPred_eq, HeisenbergGroup.inv_y, HeisenbergGroup.inv_z] at ha ⊢
            exact ⟨by simp [ha.1], by simp [ha.1, ha.2]⟩ }
      have hle : H₁ ≤ K := Subgroup.closure_le K |>.mpr fun x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        exact ⟨rfl, rfl⟩
      exact hle hg
    · rintro ⟨hy, hz⟩
      have hpow : h₁ ^ g.x.val = g := by
        rw [pow_eq_mkVec]
        ext <;> simp [h₁, hy, hz]
      rw [← hpow]
      exact H₁.pow_mem (Subgroup.subset_closure (Set.mem_singleton h₁)) g.x.val
  have hH1_card : Nat.card H₁ = 4 := by
    let e : ↥H₁ ≃ ZMod (2 ^ 2) :=
      { toFun := fun g ↦ g.1.x
        invFun := fun x ↦ ⟨mkVec x 0 0, (hmem_H1 _).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          obtain ⟨hy, hz⟩ := (hmem_H1 g).mp hg
          exact Subtype.ext (HeisenbergGroup.ext rfl hy.symm hz.symm)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
    norm_num
  have hC1 : Nat.card ↥(centralizer (H₁ : Set (ModHeisenberg (2 ^ 2)))) = 16 := by
    have hceq : centralizer (H₁ : Set (ModHeisenberg (2 ^ 2))) =
        centralizer ({h₁} : Set (ModHeisenberg (2 ^ 2))) := Subgroup.centralizer_closure _
    rw [hceq]
    let e : ↥(centralizer ({h₁} : Set (ModHeisenberg (2 ^ 2)))) ≃
        ZMod (2 ^ 2) × ZMod (2 ^ 2) :=
      { toFun := fun g ↦ (g.1.x, g.1.z)
        invFun := fun xz ↦ ⟨mkVec xz.1 xz.2 0, by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change (1 : ZMod (2 ^ 2)) * 0 - 0 * xz.1 = 0
          ring⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hg
          have hy0 : g.y = 0 := by
            change (1 : ZMod (2 ^ 2)) * g.y - 0 * g.x = 0 at hg
            simpa using hg
          exact Subtype.ext (HeisenbergGroup.ext rfl hy0.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
    norm_num
  have hCq : Nat.card ↥(centralizer (H₁.map (heisenbergProj 2 2) :
      Set (ModHeisenberg (2 ^ 1)))) = 4 := by
    have hmul := card_centralizer_eq_pow_delta_mul hp2 (by omega : 1 ≤ 2) H₁
    rw [hC1, hdelta] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2 ^ 2)
      (hmul.symm.trans (by norm_num : 16 = 2 ^ 2 * 4))
  have hm1 : H₁.chermakDelgadoMeasure = 64 := by
    rw [Subgroup.chermakDelgadoMeasure_def, hH1_card, hC1]
  have hms1 : H₁.pseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 128 := by
    rw [pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure hp2 (by omega : 1 ≤ 2) H₁,
      hdelta, hm1]
    norm_num
  exact ⟨hS1, hI1, by simp [I₁], hdelta, hH1_card, hC1, hCq, hm1, hms1⟩

/-- Non-vacuity witness in `ModHeisenberg (2 ^ 2)` attaining `δ = 1`:
`H₂ = ⊤` with explicit generating set and injective set `S₂ = I₂ = {mkVec 1 0 0, mkVec 0 0 1}`
satisfies `IsSpecialGenSet`, `IsInjectiveSet`, `|I₂| = 2`, `δ(⊤) = 1`,
`|C(⊤)| = 4 = 2¹ * |C(q(⊤))|`, `m(⊤) = 256` (`⊤ ∈ 𝒞𝒟`), and
`m_s(⊤) = 1024 = 2² * m(⊤)` (`⊤ ∈ 𝒫𝒞𝒟`). -/
theorem nonvacuity_witness_delta_one_mod4 :
    let a : ModHeisenberg (2 ^ 2) := mkVec 1 0 0
    let b : ModHeisenberg (2 ^ 2) := mkVec 0 0 1
    let H₂ : Subgroup (ModHeisenberg (2 ^ 2)) := ⊤
    let S₂ : Set (ModHeisenberg (2 ^ 2)) := {a, b}
    let I₂ : Set (ModHeisenberg (2 ^ 2)) := {a, b}
    have : Finite (ModHeisenberg (2 ^ 2)) := modHeisenberg_finite (by norm_num)
    IsSpecialGenSet H₂ S₂ ∧
      IsInjectiveSet S₂ I₂ ∧
      I₂.ncard = 2 ∧
      delta H₂ = 1 ∧
      Nat.card ↥(centralizer (H₂ : Set (ModHeisenberg (2 ^ 2)))) = 4 ∧
      Nat.card ↥(centralizer (H₂.map (heisenbergProj 2 2) : Set (ModHeisenberg (2 ^ 1)))) = 2 ∧
      H₂.chermakDelgadoMeasure = 256 ∧
      H₂.pseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 1024 ∧
      H₂.IsChermakDelgado ∧
      H₂.IsPseudoChermakDelgado (heisenbergProj 2 2) := by
  intro a b H₂ S₂ I₂
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have ha_nc : a ∉ center (ModHeisenberg (2 ^ 2)) := by rw [mem_center_iff]; decide
  have hb_nc : b ∉ center (ModHeisenberg (2 ^ 2)) := by rw [mem_center_iff]; decide
  have hab : a ≠ b := fun h ↦ (by decide : (1 : ZMod (2 ^ 2)) ≠ 0) (congrArg HeisenbergGroup.x h)
  have hnc_eq : nonCentral S₂ = {a, b} := by
    ext x
    simp only [mem_nonCentral_iff, S₂, Set.mem_insert_iff, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> assumption
  have hnu_a : nuElt a = 0 := by rw [nuElt_def]; simp [a, zmodPartK_mod4_one]
  have hnu_b : nuElt b = 0 := by rw [nuElt_def]; simp [b, zmodPartK_mod4_one]
  have hnu_S : nuSet (nonCentral S₂) = 0 := by
    rw [hnc_eq, nuSet_pair_eq_min, hnu_a, hnu_b, min_self]
  have hcl : Subgroup.closure S₂ = H₂ := by
    refine eq_top_iff.mpr fun g _ ↦ ?_
    have ha_mem : a ∈ Subgroup.closure S₂ := Subgroup.subset_closure (by simp [S₂])
    have hb_mem : b ∈ Subgroup.closure S₂ := Subgroup.subset_closure (by simp [S₂])
    have hc_mem : ⁅a, b⁆ ∈ Subgroup.closure S₂ := by
      rw [commutatorElement_def]
      exact (Subgroup.closure S₂).mul_mem
        ((Subgroup.closure S₂).mul_mem ((Subgroup.closure S₂).mul_mem ha_mem hb_mem)
          (inv_mem ha_mem))
        (inv_mem hb_mem)
    have hc_eq : ⁅a, b⁆ = mkVec 0 1 0 := by
      rw [commutatorElement_eq_mkVec]
      ext <;> simp [a, b]
    have hprod : ⁅a, b⁆ ^ (g.z - g.x * g.y).val * a ^ g.x.val * b ^ g.y.val = g := by
      rw [hc_eq, pow_eq_mkVec, pow_eq_mkVec, pow_eq_mkVec]
      ext <;> simp [a, b]
    rw [← hprod]
    exact (Subgroup.closure S₂).mul_mem
      ((Subgroup.closure S₂).mul_mem ((Subgroup.closure S₂).pow_mem hc_mem _)
        ((Subgroup.closure S₂).pow_mem ha_mem _))
      ((Subgroup.closure S₂).pow_mem hb_mem _)
  have hS2 : IsSpecialGenSet H₂ S₂ := by
    refine ⟨hcl, Or.inr ⟨a, by simp [hnc_eq], hnu_a.trans hnu_S.symm, fun x hx hxa w heq ↦ ?_⟩⟩
    rw [hnc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hxa
    · rw [equivModCenter_iff_eq_xy, pow_eq_mkVec] at heq
      have hy0 : (1 : ZMod (2 ^ 2)) = 0 := by simpa [a, b] using heq.2
      exact absurd hy0 (by decide)
  have hI2 : IsInjectiveSet S₂ I₂ := by
    refine ⟨⟨by rw [hnc_eq], by rw [Set.ncard_pair hab],
      fun _ ↦ ⟨by rw [hnc_eq], ⟨a, by simp [hnc_eq], hnu_a.trans hnu_S.symm⟩⟩,
      fun _ ↦ ⟨a, b, hab, rfl, hnu_a.trans hnu_S.symm, fun hj hhj hja ↦ ?_⟩⟩,
      fun J hJ ↦ (hJ.2.1).trans_eq (Set.ncard_pair hab).symm⟩
    rw [hnc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hhj
    rcases hhj with rfl | rfl
    · exact absurd rfl hja
    · exact le_rfl
  have hdelta : delta H₂ = 1 := by
    rw [delta_eq_three_sub_ncard hp2 (by omega : 1 ≤ 2) ⟨S₂, hS2, hI2⟩, Set.ncard_pair hab]
  have hC2 : Nat.card ↥(centralizer (H₂ : Set (ModHeisenberg (2 ^ 2)))) = 4 := by
    have hceq : centralizer (H₂ : Set (ModHeisenberg (2 ^ 2))) =
        center (ModHeisenberg (2 ^ 2)) := by
      ext g
      simp [H₂, Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff, eq_comm]
    rw [hceq, card_center_modHeisenberg_pow hp2 2]
    norm_num
  have hCq : Nat.card ↥(centralizer (H₂.map (heisenbergProj 2 2) :
      Set (ModHeisenberg (2 ^ 1)))) = 2 := by
    have hmul := card_centralizer_eq_pow_delta_mul hp2 (by omega : 1 ≤ 2) H₂
    rw [hC2, hdelta] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2 ^ 1)
      (hmul.symm.trans (by norm_num : 4 = 2 ^ 1 * 2))
  have hm2 : H₂.chermakDelgadoMeasure = 256 := by
    rw [Subgroup.chermakDelgadoMeasure_top, card_modHeisenberg, card_center_modHeisenberg_pow hp2 2]
    norm_num
  have hms2 : H₂.pseudoChermakDelgadoMeasure (heisenbergProj 2 2) = 1024 := by
    rw [pseudoChermakDelgadoMeasure_eq_pow_mul_chermakDelgadoMeasure hp2 (by omega : 1 ≤ 2) H₂,
      hdelta, hm2]
    norm_num
  exact ⟨hS2, hI2, Set.ncard_pair hab, hdelta, hC2, hCq, hm2, hms2,
    top_isChermakDelgado_modHeisenberg_pow hp2 2,
    top_isPseudoChermakDelgado_heisenbergProj hp2⟩

end NonVacuityChecks

end Papers.arxiv_2405_07080
