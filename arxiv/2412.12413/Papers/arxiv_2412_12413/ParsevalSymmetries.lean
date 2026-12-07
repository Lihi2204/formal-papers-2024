module

public import Papers.arxiv_2412_12413.ParsevalCycles

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Parseval Frame Cycle Symmetries and Multiplicity Sets

Formalization in Lean with standard axioms of the $S_k$ and $S_T$ group symmetries on
exponent-index tuples, double-orbit cardinalities, and multiplicity profile sets from Appendix A.3
(and the opening of Appendix A.4) of Albert Senen-Cerda, *"The suboptimality ratio of projective
measurements restricted to low-rank subspaces"*, `arXiv:2412.12413v1` (see
`Papers/arxiv_2412_12413/ParsevalOrbits.lean` for frequencies, frequency domination, cycle-factor
polynomial expansions, and large-$T$ asymptotics).

## Main declarations

- `Papers.arxiv_2412_12413.permIndexAct`,
  `Papers.arxiv_2412_12413.PermOrbit`,
  `Papers.arxiv_2412_12413.permOrbit_eq_iff_expIndexMult_eq`,
  `Papers.arxiv_2412_12413.card_permOrbit_eq_multinomial`,
  `Papers.arxiv_2412_12413.action_not_well_defined_example`,
  `Papers.arxiv_2412_12413.diagonal_factor_mem_allAppearingFactors_perm_iff`: position-permutation
  group action of $S_k$ on $\mathfrak{L}(k)$, quotient $\bar{\mathcal{G}}(k)$, multinomial orbit
  cardinality, counterexample showing non-invariance of general factor sets under $S_k$, and
  invariance for diagonal cycle factors.
- `Papers.arxiv_2412_12413.blockPermAct`,
  `Papers.arxiv_2412_12413.DoubleOrbit`,
  `Papers.arxiv_2412_12413.allAppearingFactors_blockPermAct`,
  `Papers.arxiv_2412_12413.permProb_appearsInForPerm_blockPermAct`,
  `Papers.arxiv_2412_12413.doubleOrbitNumDistinct`,
  `Papers.arxiv_2412_12413.doubleOrbitMetaMultinomial`,
  `Papers.arxiv_2412_12413.card_doubleOrbit_eq`,
  `Papers.arxiv_2412_12413.doubleOrbitCard`,
  `Papers.arxiv_2412_12413.ExpFactorData.toDoubleOrbit`: block-relabeling group action of $S_T$
  on $\bar{\mathcal{G}}(k)$, quotient $G(k)$, invariance of factor sets and occurrence
  probabilities, and exact orbit cardinality
  $|\Delta| = \binom{T}{n(\Delta)} \binom{n(\Delta)}{\mathbf{z}(\Delta)}$.
- `Papers.arxiv_2412_12413.multSet`,
  `Papers.arxiv_2412_12413.allMultSet`,
  `Papers.arxiv_2412_12413.biUnion_multSet_eq_allMultSet`: multiplicity profile sets
  $\mathcal{M}(k, l)$ and $\mathcal{M}(k)$ and their disjoint union decomposition.

## Source correspondence

- Source TeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Appendix A.3 (lines 2404–2534): `permIndexAct`, `PermOrbit`,
    `card_permOrbit_eq_multinomial`, `action_not_well_defined_example`,
    `diagonal_factor_mem_allAppearingFactors_perm_iff`, `blockPermAct`, `DoubleOrbit`,
    `allAppearingFactors_blockPermAct`, `permProb_appearsInForPerm_blockPermAct`,
    `card_doubleOrbit_eq`, `doubleOrbitCard`.
  - Appendix A.4 (lines 2536–2549, Eqs. (144)–(145) at lines 2539–2545):
    `multSet`, `allMultSet`, `biUnion_multSet_eq_allMultSet`.
-/

public section

noncomputable section

open scoped BigOperators Nat

namespace Papers.arxiv_2412_12413

/-! ### Helper Bridges and Orbit-Stabilizer Preliminaries -/

section Helpers

private lemma permVertex_eq {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T) (q : Fin r) :
    permVertex π t q = π (cycleBlockEquiv T r (t, q)) := rfl

private lemma cycleFactor_isDiagonal_iff {m k : ℕ} (V : CycleFactor m k) :
    V.isDiagonal ↔ ∀ e ∈ V.edges, e.1 = e.2 := Iff.rfl

private lemma expIndexCard_eq {T k : ℕ} (ℓ : ExpIndex T k) :
    expIndexCard ℓ = (expIndexSupport ℓ).card := rfl

private lemma expIndexMult_eq {T k : ℕ} (ℓ : ExpIndex T k) (t : Fin T) :
    expIndexMult ℓ t = (Finset.univ.filter fun j : Fin k ↦ ℓ j = t).card := rfl

private lemma expFactorData_numDistinct_eq {T r k : ℕ} (Γ : ExpFactorData T r k) :
    Γ.numDistinct = expIndexCard Γ.index := rfl

private lemma appearsInForPerm_iff {T r k : ℕ} (V : CycleFactor (T * r) k)
    (Γ : ExpFactorData T r k) (π : Equiv.Perm (Fin (T * r))) :
    AppearsInForPerm V Γ π ↔ V ∈ appearingFactors T r k Γ.index π := Iff.rfl

private lemma metaMultFinset_eq {T k : ℕ} (ℓ : ExpIndex T k) :
    metaMultFinset ℓ = (expIndexSupport ℓ).image (expIndexMult ℓ) := rfl

private lemma metaMult_eq {T k : ℕ} (ℓ : ExpIndex T k) (m : ℕ) :
    metaMult ℓ m = ((expIndexSupport ℓ).filter fun t ↦ expIndexMult ℓ t = m).card := rfl

private lemma iterate_finNext_val_aux {k : ℕ} (n : ℕ) (j : Fin k) :
    (finNext^[n] j).1 = (j.1 + n) % k := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((finNext^[n] j).1 + 1) % k = (j.1 + (n + 1)) % k
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Construct a permutation matching two functions with equal fiber cardinalities. -/
theorem perm_of_fiber_card_eq {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β)
    (h : ∀ b : β,
      (Finset.univ.filter fun a ↦ f a = b).card = (Finset.univ.filter fun a ↦ g a = b).card) :
    ∃ σ : Equiv.Perm α, ∀ a : α, g (σ a) = f a := by
  classical
  let e : ∀ b : β, { a : α // f a = b } ≃ { a : α // g a = b } := fun b ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact h b)
  let σ : Equiv.Perm α :=
    ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaFiberEquiv g)
  refine ⟨σ, fun a ↦ ?_⟩
  change g (e (f a) ⟨a, rfl⟩).1 = f a
  exact (e (f a) ⟨a, rfl⟩).2

private lemma card_perm_comp_eq_aux {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    Fintype.card { σ : Equiv.Perm α // ∀ a, f (σ a) = f a } =
      ∏ b ∈ Finset.univ.image f, (Finset.univ.filter fun a ↦ f a = b).card ! := by
  classical
  let e : α ≃ Σ b : Finset.univ.image f, { a : α // f a = b.1 } :=
    { toFun := fun a ↦ ⟨⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩, ⟨a, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨b, hb⟩, ⟨a, ha⟩⟩; obtain rfl : b = f a := ha.symm; rfl }
  let Φ : { σ : Equiv.Perm α // ∀ a, f (σ a) = f a } ≃
      ∀ b : Finset.univ.image f, Equiv.Perm { a : α // f a = b.1 } :=
    { toFun := fun ⟨σ, hσ⟩ b ↦
        { toFun := fun ⟨a, ha⟩ ↦ ⟨σ a, ha ▸ hσ a⟩
          invFun := fun ⟨a, ha⟩ ↦ ⟨σ.symm a, by
            have h := hσ (σ.symm a); rw [Equiv.apply_symm_apply] at h; exact h.symm.trans ha⟩
          left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply σ a)
          right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply σ a) }
      invFun := fun τ ↦
        ⟨(Equiv.permCongr e.symm) (Equiv.sigmaCongrRight τ), fun a ↦ by
          change f (e.symm ((Equiv.sigmaCongrRight τ) (e a))) = f a
          have he : e a = ⟨⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩, ⟨a, rfl⟩⟩ := rfl
          rw [he, Equiv.sigmaCongrRight_apply]
          exact ((τ ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩) ⟨a, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext a; rfl
      right_inv := fun τ ↦ by
        ext b ⟨a, ha⟩
        have hb : (⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ :
            Finset.univ.image f) = b := Subtype.ext ha
        change (e.symm ((Equiv.sigmaCongrRight τ) (e a))) = (τ b ⟨a, ha⟩).1
        have he : e a = ⟨⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩, ⟨a, rfl⟩⟩ := rfl
        rw [he, Equiv.sigmaCongrRight_apply]
        obtain rfl : b = ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩ := hb.symm
        rfl }
  rw [Fintype.card_congr Φ, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_subtype]
  rw [← Finset.prod_coe_sort (Finset.univ.image f)
    (fun b ↦ (Finset.univ.filter fun a ↦ f a = b).card !)]

end Helpers

/-! ### First Group Action by $S_k$ (Appendix A.3) -/

section FirstGroupAction

/-- Left action of $S_k$ on exponent-index tuples $\ell \in \mathfrak{L}(k) = [T]^k$ by
permuting positions: $(g \cdot \ell)_j = \ell_{g^{-1}(j)}$. -/
@[expose] def permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) : ExpIndex T k :=
  fun j ↦ ℓ (g.symm j)

theorem permIndexAct_def {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    permIndexAct g ℓ = fun j ↦ ℓ (g.symm j) := rfl

@[simp, grind =]
theorem permIndexAct_apply {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) (j : Fin k) :
    permIndexAct g ℓ j = ℓ (g.symm j) := rfl

theorem permIndexAct_one {T k : ℕ} (ℓ : ExpIndex T k) :
    permIndexAct (1 : Equiv.Perm (Fin k)) ℓ = ℓ := rfl

theorem permIndexAct_mul {T k : ℕ} (g₁ g₂ : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    permIndexAct (g₁ * g₂) ℓ = permIndexAct g₁ (permIndexAct g₂ ℓ) := rfl

@[simp]
theorem permIndexAct_symm_cancel {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    permIndexAct g⁻¹ (permIndexAct g ℓ) = ℓ := by
  funext j
  simp only [permIndexAct_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply]

@[simp]
theorem permIndexAct_cancel_symm {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    permIndexAct g (permIndexAct g⁻¹ ℓ) = ℓ := by
  funext j
  simp only [permIndexAct_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Position-permutation action of $S_k$ on exponent-index tuples $\ell \in \mathfrak{L}(k)$. -/
@[instance_reducible]
scoped instance instMulActionPermExpIndex (T k : ℕ) :
    MulAction (Equiv.Perm (Fin k)) (ExpIndex T k) where
  smul := permIndexAct
  one_smul := permIndexAct_one
  mul_smul := permIndexAct_mul

/-- Quotient $\bar{\mathcal{G}}(k) = \mathfrak{L}(k) / S_k$ of exponent-index tuples under the
position-permutation action of $S_k$. -/
abbrev PermOrbit (T k : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (ExpIndex T k)

/-- Decidable orbit equivalence for the $S_k$ action on exponent-index tuples. -/
scoped instance instDecidableRelOrbitRelPermExpIndex (T k : ℕ) :
    DecidableRel (MulAction.orbitRel (Equiv.Perm (Fin k)) (ExpIndex T k)).r :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- Finiteness of each $S_k$-orbit in $\mathfrak{L}(k)$. -/
scoped instance instFintypeOrbitPermExpIndex (T k : ℕ) (ℓ : ExpIndex T k) :
    Fintype (MulAction.orbit (Equiv.Perm (Fin k)) ℓ) :=
  Fintype.ofFinite _

/-- Support $N(g \cdot \ell) = N(\ell)$ is invariant under position permutations. -/
@[simp]
theorem expIndexSupport_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    expIndexSupport (permIndexAct g ℓ) = expIndexSupport ℓ := by
  ext t
  simp only [mem_expIndexSupport_iff, permIndexAct_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨g.symm j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨g j, by simpa using hj⟩⟩

/-- Distinct block count $n(g \cdot \ell) = n(\ell)$ is invariant under position permutations. -/
@[simp]
theorem expIndexCard_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    expIndexCard (permIndexAct g ℓ) = expIndexCard ℓ :=
  congrArg Finset.card (expIndexSupport_permIndexAct g ℓ)

/-- Block-index multiplicities are invariant under position permutations. -/
@[simp]
theorem expIndexMult_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k)
    (t : Fin T) :
    expIndexMult (permIndexAct g ℓ) t = expIndexMult ℓ t := by
  simp only [expIndexMult_eq, permIndexAct_apply]
  exact Finset.card_nbij (fun j ↦ g.symm j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun j₁ _ j₂ _ h ↦ g.symm.injective h)
    (fun j hj ↦ ⟨g j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)

/-- Multinomial coefficient $\binom{k}{\mathbf{k}(g \cdot \ell)} = \binom{k}{\mathbf{k}(\ell)}$ is
invariant under position permutations. -/
@[simp]
theorem expIndexMultinomial_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    expIndexMultinomial (permIndexAct g ℓ) = expIndexMultinomial ℓ :=
  congr_arg₂ Nat.multinomial (expIndexSupport_permIndexAct g ℓ)
    (funext (expIndexMult_permIndexAct g ℓ))

theorem metaMultFinset_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    metaMultFinset (permIndexAct g ℓ) = metaMultFinset ℓ := by
  simp only [metaMultFinset_eq, expIndexSupport_permIndexAct]
  congr 1; ext t; exact expIndexMult_permIndexAct g ℓ t

theorem metaMult_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) (m : ℕ) :
    metaMult (permIndexAct g ℓ) m = metaMult ℓ m := by
  simp only [metaMult_eq, expIndexSupport_permIndexAct, expIndexMult_permIndexAct]

theorem metaMultinomial_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    metaMultinomial (permIndexAct g ℓ) = metaMultinomial ℓ :=
  congr_arg₂ Nat.multinomial (metaMultFinset_permIndexAct g ℓ)
    (funext (metaMult_permIndexAct g ℓ))

theorem permOrbit_eq_iff_expIndexMult_eq {T k : ℕ} (ℓ₁ ℓ₂ : ExpIndex T k) :
    (Quotient.mk'' ℓ₁ : PermOrbit T k) = Quotient.mk'' ℓ₂ ↔
      ∀ t : Fin T, expIndexMult ℓ₁ t = expIndexMult ℓ₂ t := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ t ↦ ?_, fun h ↦ ?_⟩
  · rw [← hg]; exact expIndexMult_permIndexAct g ℓ₂ t
  · obtain ⟨σ, hσ⟩ := perm_of_fiber_card_eq ℓ₁ ℓ₂ h
    refine ⟨σ.symm, funext fun j ↦ ?_⟩
    change ℓ₂ (σ.symm.symm j) = ℓ₁ j
    simpa using hσ j

/-- Cardinality of the $S_k$-orbit of $\ell \in \mathfrak{L}(k)$ equals the multinomial
coefficient $\binom{k}{\mathbf{k}(\ell)}$. -/
theorem card_permOrbit_eq_multinomial {T k : ℕ} (ℓ : ExpIndex T k) :
    Fintype.card (MulAction.orbit (Equiv.Perm (Fin k)) ℓ) = expIndexMultinomial ℓ := by
  have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin k)) ℓ
  have eStab : MulAction.stabilizer (Equiv.Perm (Fin k)) ℓ ≃
      { σ : Equiv.Perm (Fin k) // ∀ a : Fin k, ℓ (σ a) = ℓ a } :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g.symm, fun j ↦ congrFun hg j⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ.symm, funext fun j ↦ by
        change ℓ (σ.symm.symm j) = ℓ j; simp [hσ j]⟩
      left_inv := fun ⟨g, _⟩ ↦ by ext j; simp
      right_inv := fun ⟨σ, _⟩ ↦ by ext j; simp }
  have hsupp_eq : expIndexSupport ℓ = Finset.univ.image ℓ := by
    ext t; simp [mem_expIndexSupport_iff]
  have hStab : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin k)) ℓ) =
      ∏ t ∈ expIndexSupport ℓ, (expIndexMult ℓ t)! := by
    rw [Fintype.card_congr eStab]
    have haux : Fintype.card { σ : Equiv.Perm (Fin k) // ∀ a : Fin k, ℓ (σ a) = ℓ a } =
        ∏ b ∈ Finset.univ.image ℓ, (Finset.univ.filter fun a ↦ ℓ a = b).card ! := by
      convert card_perm_comp_eq_aux ℓ
    rw [haux, ← hsupp_eq]
    rfl
  rw [hStab, Fintype.card_perm, Fintype.card_fin, mul_comm,
    ← prod_factorial_expIndexMult_mul_multinomial ℓ] at hOS
  have hpos : 0 < ∏ t ∈ expIndexSupport ℓ, (expIndexMult ℓ t)! :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  exact Nat.mul_left_cancel hpos hOS

/-- Cycle factor of length $4$ consisting of two symmetric 2-cycles $(a, b)(b, a)(c, d)(d, c)$. -/
def twoSwapFactor (m : ℕ) (a b c d : Fin m) : CycleFactor m 4 where
  edges := ↑[(a, b), (b, a), (c, d), (d, c)]
  card_eq := rfl
  balanced := fun x ↦ by
    simp only [Multiset.filter_coe, List.filter_cons, List.filter_nil, apply_ite List.length,
      List.length_nil, List.length_cons, Multiset.coe_card]
    by_cases hax : a = x <;> by_cases hbx : b = x <;>
      by_cases hcx : c = x <;> by_cases hdx : d = x <;>
      simp [hax, hbx, hcx, hdx]

/-- Counterexample showing that the position-permutation action of $S_k$ does not preserve
appearing cycle-factor sets $B(\ell)$ in general: for $k = 4$, $\ell_1 = (0, 0, 1, 1)$ and
$\ell_2 = (0, 1, 0, 1)$ lie in the same $S_4$-orbit, while the factor
$(0, 1)(1, 0)(r, r+1)(r+1, r)$ belongs to $B(\ell_1)$ but not $B(\ell_2)$. -/
theorem action_not_well_defined_example {T r : ℕ} (hT : 2 ≤ T) (hr : 2 ≤ r) :
    let _ : NeZero T := ⟨by omega⟩
    let _ : NeZero (T * r) := ⟨by positivity⟩
    let ℓ₁ : ExpIndex T 4 := ![0, 0, 1, 1]
    let ℓ₂ : ExpIndex T 4 := ![0, 1, 0, 1]
    let a₀ : Fin (T * r) := ⟨0, by positivity⟩
    let a₁ : Fin (T * r) := ⟨1, by nlinarith⟩
    let ar : Fin (T * r) := ⟨r, by nlinarith⟩
    let ar1 : Fin (T * r) := ⟨r + 1, by nlinarith⟩
    let V : CycleFactor (T * r) 4 := twoSwapFactor (T * r) a₀ a₁ ar ar1
    ℓ₂ ∈ MulAction.orbit (Equiv.Perm (Fin 4)) ℓ₁ ∧
      V ∈ allAppearingFactors T r 4 ℓ₁ ∧
      V ∉ allAppearingFactors T r 4 ℓ₂ := by
  intro _ _ ℓ₁ ℓ₂ a₀ a₁ ar ar1 V
  refine ⟨⟨Equiv.swap 1 2, by ext j; fin_cases j <;> rfl⟩, ?_, ?_⟩
  · let b₀ : Fin r := ⟨0, by omega⟩
    let b₁ : Fin r := ⟨1, by omega⟩
    rw [mem_allAppearingFactors_iff]
    refine ⟨(1 : Equiv.Perm (Fin (T * r))),
      (mem_appearingFactors_iff ℓ₁ (1 : Equiv.Perm (Fin (T * r))) V).mpr
        ⟨![b₀, b₁, b₀, b₁], ?_⟩⟩
    have h0 : permVertex (1 : Equiv.Perm (Fin (T * r))) (0 : Fin T) b₀ = a₀ := by
      ext; simp [permVertex_eq, cycleBlockEquiv_apply, b₀, a₀]
    have h1 : permVertex (1 : Equiv.Perm (Fin (T * r))) (0 : Fin T) b₁ = a₁ := by
      ext; simp [permVertex_eq, cycleBlockEquiv_apply, b₁, a₁]
    have hr0 : permVertex (1 : Equiv.Perm (Fin (T * r))) (1 : Fin T) b₀ = ar := by
      ext; simp [permVertex_eq, cycleBlockEquiv_apply, Nat.mod_eq_of_lt (by omega : 1 < T), b₀, ar]
    have hr1 : permVertex (1 : Equiv.Perm (Fin (T * r))) (1 : Fin T) b₁ = ar1 := by
      ext
      simp [permVertex_eq, cycleBlockEquiv_apply, Nat.mod_eq_of_lt (by omega : 1 < T), b₁, ar1]
    have huniv : (Finset.univ : Finset (Fin 4)).val = ↑[(0 : Fin 4), 1, 2, 3] := by decide
    have hfn : finNext (0 : Fin 4) = 1 ∧ finNext (1 : Fin 4) = 2 ∧
        finNext (2 : Fin 4) = 3 ∧ finNext (3 : Fin 4) = 0 :=
      ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩
    rw [huniv]
    simp [ℓ₁, V, twoSwapFactor, hfn, h0, h1, hr0, hr1]
  · rw [mem_allAppearingFactors_iff]
    rintro ⟨π, hVπ⟩
    rw [mem_appearingFactors_iff] at hVπ
    obtain ⟨pos, hpos⟩ := hVπ
    let u : Fin 4 → Fin (T * r) := fun j ↦ permVertex π (ℓ₂ j) (pos j)
    let w : Fin 4 → Fin (T * r) := fun j ↦ permVertex π (ℓ₂ j) (pos (finNext j))
    have hu_mem : ∀ j : Fin 4, (u j, w j) ∈ V.edges := fun j ↦ by
      rw [← hpos]; exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hne_diag : ∀ e ∈ V.edges, e.1 ≠ e.2 := by
      intro e he
      have h01 : a₀ ≠ a₁ := fun h ↦ by have := congrArg Fin.val h; simp [a₀, a₁] at this
      have hrr1 : ar ≠ ar1 := fun h ↦ by have := congrArg Fin.val h; simp [ar, ar1] at this
      change e ∈ ([(a₀, a₁), (a₁, a₀), (ar, ar1), (ar1, ar)] :
        List (Fin (T * r) × Fin (T * r))) at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      exacts [h01, h01.symm, hrr1, hrr1.symm]
    have hrev_mem : ∀ e ∈ V.edges, (e.2, e.1) ∈ V.edges := by
      intro e he
      change e ∈ ([(a₀, a₁), (a₁, a₀), (ar, ar1), (ar1, ar)] :
        List (Fin (T * r) × Fin (T * r))) at he
      change (e.2, e.1) ∈ ([(a₀, a₁), (a₁, a₀), (ar, ar1), (ar1, ar)] :
        List (Fin (T * r) × Fin (T * r)))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      rcases he with rfl | rfl | rfl | rfl <;> simp
    have hnot_in_1 : (u 1, w 1) ≠ (w 0, u 0) := fun h ↦ by
      have hb := congrArg Fin.val (congrArg (permBlock π ∘ Prod.fst) h)
      simp [u, w, ℓ₂] at hb
      omega
    have hnot_in_3 : (u 3, w 3) ≠ (w 0, u 0) := fun h ↦ by
      have hb := congrArg Fin.val (congrArg (permBlock π ∘ Prod.fst) h)
      simp [u, w, ℓ₂] at hb
      omega
    have hw0u0_mem : (w 0, u 0) ∈ Finset.univ.val.map fun j : Fin 4 ↦ (u j, w j) := by
      rw [hpos]; exact hrev_mem _ (hu_mem 0)
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hw0u0_mem
    have hj2 : j = 2 := by
      fin_cases j
      · exact False.elim (hne_diag _ (hu_mem 0) (congrArg Prod.fst hj))
      · exact False.elim (hnot_in_1 hj)
      · rfl
      · exact False.elim (hnot_in_3 hj)
    subst hj2
    have hw0u2 : w 0 = u 2 := (congrArg Prod.fst hj).symm
    have hpos12 : pos 1 = pos 2 := by
      have hp := congrArg (permPos π) hw0u2
      have hfn0 : finNext (0 : Fin 4) = 1 := Fin.ext (by simp)
      simpa [w, u, hfn0] using hp
    have hu1w1 : u 1 = w 1 := by
      have hfn1 : finNext (1 : Fin 4) = 2 := Fin.ext (by simp)
      simp [u, w, ℓ₂, hfn1, hpos12]
    exact hne_diag _ (hu_mem 1) hu1w1

/-- Diagonal cycle factors (products of squared vector norms) are invariant under the
position-permutation action of $S_k$: if $V$ is diagonal, then $V \in B(g \cdot \ell) \iff
V \in B(\ell)$. -/
theorem diagonal_factor_mem_allAppearingFactors_perm_iff {T r k : ℕ}
    {V : CycleFactor (T * r) k} (hdiag : V.isDiagonal)
    (g : Equiv.Perm (Fin k)) (ℓ : ExpIndex T k) :
    V ∈ allAppearingFactors T r k (permIndexAct g ℓ) ↔ V ∈ allAppearingFactors T r k ℓ := by
  suffices h : ∀ (g' : Equiv.Perm (Fin k)) (ℓ' : ExpIndex T k),
      V ∈ allAppearingFactors T r k ℓ' →
      V ∈ allAppearingFactors T r k (permIndexAct g' ℓ') from
    ⟨fun hm ↦ by simpa using h g⁻¹ (permIndexAct g ℓ) hm, h g ℓ⟩
  intro g' ℓ' hmem
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have heq : permIndexAct g' ℓ' = ℓ' := funext fun j ↦ Fin.elim0 j
    rwa [heq]
  · rw [mem_allAppearingFactors_iff] at hmem ⊢
    obtain ⟨π, hVπ⟩ := hmem
    rw [mem_appearingFactors_iff] at hVπ
    obtain ⟨pos, hpos⟩ := hVπ
    have hconst : ∀ j : Fin k, pos j = pos ⟨0, hk⟩ := by
      have hstep : ∀ n : ℕ, pos (finNext^[n] ⟨0, hk⟩) = pos ⟨0, hk⟩ := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          set j := finNext^[n] ⟨0, hk⟩
          have hedge : (permVertex π (ℓ' j) (pos j),
              permVertex π (ℓ' j) (pos (finNext j))) ∈ V.edges := by
            rw [← hpos]; exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
          have hp : permVertex π (ℓ' j) (pos j) =
              permVertex π (ℓ' j) (pos (finNext j)) :=
            (cycleFactor_isDiagonal_iff V).mp hdiag _ hedge
          exact (congrArg Prod.snd (@permVertex_injective T r π
            (ℓ' j, pos j) (ℓ' j, pos (finNext j)) hp)).symm.trans ih
      intro j
      have hj : finNext^[j.1] ⟨0, hk⟩ = j := by
        ext; rw [iterate_finNext_val_aux j.1 ⟨0, hk⟩, zero_add, Nat.mod_eq_of_lt j.2]
      exact hj ▸ hstep j.1
    refine ⟨π, (mem_appearingFactors_iff _ _ _).mpr ⟨fun _ ↦ pos ⟨0, hk⟩, ?_⟩⟩
    have hmap_const : (Finset.univ.val.map fun j : Fin k ↦
        (permVertex π (ℓ' j) (pos ⟨0, hk⟩), permVertex π (ℓ' j) (pos ⟨0, hk⟩))) = V.edges := by
      simpa [hconst] using hpos
    rw [← hmap_const]
    have huniv_perm : (Finset.univ : Finset (Fin k)).val.map g'.symm = Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_equiv g'.symm)
    conv_rhs => rw [← huniv_perm, Multiset.map_map]
    rfl

end FirstGroupAction

/-! ### Second Group Action by $S_T$ (Appendix A.3) -/

section SecondGroupAction

/-- Left action of $S_T$ on exponent-index tuples $\ell \in \mathfrak{L}(k) = [T]^k$ by
relabeling block indices: $(h \cdot \ell)_j = h(\ell_j)$. -/
@[expose] def blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) : ExpIndex T k :=
  fun j ↦ h (ℓ j)

theorem blockPermAct_def {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) :
    blockPermAct h ℓ = fun j ↦ h (ℓ j) := rfl

@[simp, grind =]
theorem blockPermAct_apply {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) (j : Fin k) :
    blockPermAct h ℓ j = h (ℓ j) := rfl

theorem blockPermAct_one {T k : ℕ} (ℓ : ExpIndex T k) :
    blockPermAct (1 : Equiv.Perm (Fin T)) ℓ = ℓ := rfl

theorem blockPermAct_mul {T k : ℕ} (h₁ h₂ : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) :
    blockPermAct (h₁ * h₂) ℓ = blockPermAct h₁ (blockPermAct h₂ ℓ) := rfl

@[simp]
theorem expIndexSupport_blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) :
    expIndexSupport (blockPermAct h ℓ) = (expIndexSupport ℓ).image h := by
  ext t
  simp only [mem_expIndexSupport_iff, Finset.mem_image, blockPermAct_apply]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨ℓ j, ⟨j, rfl⟩, hj⟩, ?_⟩
  rintro ⟨s, ⟨j, rfl⟩, hs⟩
  exact ⟨j, hs⟩

@[simp]
theorem expIndexCard_blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) :
    expIndexCard (blockPermAct h ℓ) = expIndexCard ℓ := by
  simp only [expIndexCard_eq, expIndexSupport_blockPermAct]
  exact Finset.card_image_of_injective _ h.injective

@[simp]
theorem expIndexMult_blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k)
    (t : Fin T) :
    expIndexMult (blockPermAct h ℓ) t = expIndexMult ℓ (h.symm t) := by
  simp only [expIndexMult_eq, blockPermAct_apply]
  congr 1; congr 1; ext j
  exact (Equiv.eq_symm_apply h).symm

theorem metaMultFinset_blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) :
    metaMultFinset (blockPermAct h ℓ) = metaMultFinset ℓ := by
  ext m
  simp only [metaMultFinset_eq, Finset.mem_image, expIndexSupport_blockPermAct,
    expIndexMult_blockPermAct]
  refine ⟨?_, fun ⟨t, ht, hm⟩ ↦ ⟨h t, ⟨t, ht, rfl⟩, by simpa using hm⟩⟩
  rintro ⟨_, ⟨t, ht, rfl⟩, hm⟩
  exact ⟨t, ht, by simpa using hm⟩

theorem metaMult_blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) (m : ℕ) :
    metaMult (blockPermAct h ℓ) m = metaMult ℓ m := by
  symm
  rw [metaMult_eq, metaMult_eq, expIndexSupport_blockPermAct]
  simp_rw [expIndexMult_blockPermAct]
  refine Finset.card_nbij (fun t ↦ h t)
    (fun t ht ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem h (Finset.mem_filter.mp ht).1,
        by simpa using (Finset.mem_filter.mp ht).2⟩)
    (fun t₁ _ t₂ _ ht ↦ h.injective ht)
    (fun s hs ↦ ?_)
  obtain ⟨hs_img, hs_eq⟩ := Finset.mem_filter.mp hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs_img
  exact ⟨t, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨ht, by simpa using hs_eq⟩), rfl⟩

theorem metaMultinomial_blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) :
    metaMultinomial (blockPermAct h ℓ) = metaMultinomial ℓ :=
  congr_arg₂ Nat.multinomial (metaMultFinset_blockPermAct h ℓ)
    (funext (metaMult_blockPermAct h ℓ))

/-- Block-relabeling action of $S_T$ on permutation orbits $\bar{\mathcal{G}}(k)$. -/
@[instance_reducible]
scoped instance instMulActionPermPermOrbit (T k : ℕ) :
    MulAction (Equiv.Perm (Fin T)) (PermOrbit T k) where
  smul h := Quotient.map' (blockPermAct h) fun _ _ ⟨g, hg⟩ ↦
    ⟨g, funext fun j ↦ congrArg h (congrFun hg j)⟩
  one_smul γ := Quotient.inductionOn' γ fun _ ↦ rfl
  mul_smul _ _ γ := Quotient.inductionOn' γ fun _ ↦ rfl

theorem permOrbit_smul_mk {T k : ℕ} (h : Equiv.Perm (Fin T)) (ℓ : ExpIndex T k) :
    h • (Quotient.mk'' ℓ : PermOrbit T k) = Quotient.mk'' (blockPermAct h ℓ) := rfl

/-- Quotient $G(k) = \bar{\mathcal{G}}(k) / S_T$ of permutation orbits under the
block-relabeling action of $S_T$. -/
abbrev DoubleOrbit (T k : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin T)) (PermOrbit T k)

/-- Decidable orbit equivalence for the $S_T$ action on $\bar{\mathcal{G}}(k)$. -/
scoped instance instDecidableRelOrbitRelPermPermOrbit (T k : ℕ) :
    DecidableRel (MulAction.orbitRel (Equiv.Perm (Fin T)) (PermOrbit T k)).r :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- Finiteness of each $S_T$-orbit in $\bar{\mathcal{G}}(k)$. -/
scoped instance instFintypeOrbitPermPermOrbit (T k : ℕ) (γ : PermOrbit T k) :
    Fintype (MulAction.orbit (Equiv.Perm (Fin T)) γ) :=
  Fintype.ofFinite _

/-- Finiteness of the quotient orbit fiber over $\Delta \in G(k)$. -/
scoped instance instFintypeOrbitRelQuotientOrbit (T k : ℕ) (Δ : DoubleOrbit T k) :
    Fintype (MulAction.orbitRel.Quotient.orbit Δ) :=
  Fintype.ofFinite _

private def blockLiftPerm (T r : ℕ) (h : Equiv.Perm (Fin T)) : Equiv.Perm (Fin (T * r)) :=
  ((cycleBlockEquiv T r).symm.trans (Equiv.prodCongr h (Equiv.refl (Fin r)))).trans
    (cycleBlockEquiv T r)

private lemma permVertex_trans_blockLiftPerm {T r : ℕ} (π : Equiv.Perm (Fin (T * r)))
    (h : Equiv.Perm (Fin T)) (t : Fin T) (q : Fin r) :
    permVertex ((blockLiftPerm T r h).trans π) t q = permVertex π (h t) q := by
  simp [permVertex_eq, blockLiftPerm]

private lemma appearsInForPerm_blockPermAct_iff {T r k : ℕ} (h : Equiv.Perm (Fin T))
    (ℓ : ExpIndex T k) (V : CycleFactor (T * r) k) (π : Equiv.Perm (Fin (T * r))) :
    AppearsInForPerm V ⟨blockPermAct h ℓ⟩ π ↔
      AppearsInForPerm V ⟨ℓ⟩ ((blockLiftPerm T r h).trans π) := by
  simp only [appearsInForPerm_iff, mem_appearingFactors_iff, blockPermAct_apply,
    permVertex_trans_blockLiftPerm]

/-- Appearing cycle-factor sets $B(h \cdot \ell) = B(\ell)$ are invariant under block-label
permutations $h \in S_T$. -/
theorem allAppearingFactors_blockPermAct {T r k : ℕ} (h : Equiv.Perm (Fin T))
    (ℓ : ExpIndex T k) (V : CycleFactor (T * r) k) :
    V ∈ allAppearingFactors T r k (blockPermAct h ℓ) ↔ V ∈ allAppearingFactors T r k ℓ := by
  simp only [mem_allAppearingFactors_iff]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨(blockLiftPerm T r h).trans π,
      (appearsInForPerm_blockPermAct_iff h ℓ V π).mp hπ⟩,
    fun ⟨π, hπ⟩ ↦ ⟨(blockLiftPerm T r h).symm.trans π,
      (appearsInForPerm_blockPermAct_iff h ℓ V _).mpr ?_⟩⟩
  have htr : (blockLiftPerm T r h).trans ((blockLiftPerm T r h).symm.trans π) = π := by
    ext x; simp [Equiv.trans_apply]
  rwa [htr]

/-- Permutation occurrence probabilities $\mathbb{P}_\pi[V \in B(h \cdot \ell, \pi)]$ are
invariant under block-label permutations $h \in S_T$. -/
theorem permProb_appearsInForPerm_blockPermAct {T r k : ℕ} (h : Equiv.Perm (Fin T))
    (ℓ : ExpIndex T k) (V : CycleFactor (T * r) k) :
    permProb (AppearsInForPerm V ⟨blockPermAct h ℓ⟩) = permProb (AppearsInForPerm V ⟨ℓ⟩) := by
  classical
  simp only [permProb_def]
  congr 1
  exact congrArg Nat.cast (Finset.card_nbij (fun π ↦ (blockLiftPerm T r h).trans π)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (appearsInForPerm_blockPermAct_iff h ℓ V π).mp (Finset.mem_filter.mp hπ).2⟩)
    (fun π₁ _ π₂ _ hπ ↦ by
      ext x
      exact congrArg Fin.val (by simpa using DFunLike.congr_fun hπ ((blockLiftPerm T r h).symm x)))
    (fun π hπ ↦ by
      have htr : (blockLiftPerm T r h).trans ((blockLiftPerm T r h).symm.trans π) = π := by
        ext x; simp [Equiv.trans_apply]
      refine ⟨(blockLiftPerm T r h).symm.trans π, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (appearsInForPerm_blockPermAct_iff h ℓ V _).mpr ?_⟩), htr⟩
      rw [htr]
      exact (Finset.mem_filter.mp hπ).2))

/-- Number $n(\Delta)$ of distinct block indices appearing in any representative of
$\Delta \in G(k)$. -/
@[expose] def doubleOrbitNumDistinct {T k : ℕ} (Δ : DoubleOrbit T k) : ℕ :=
  Quotient.liftOn' Δ
    (fun γ : PermOrbit T k ↦ Quotient.liftOn' γ expIndexCard
      fun ℓ₁ ℓ₂ ⟨g, hg⟩ ↦ hg ▸ expIndexCard_permIndexAct g ℓ₂)
    fun γ₁ γ₂ ⟨h, hh⟩ ↦ by
      induction γ₁ using Quotient.inductionOn' with | h ℓ₁ =>
      induction γ₂ using Quotient.inductionOn' with | h ℓ₂ =>
      obtain ⟨g, hg⟩ := Quotient.exact (hh : h • Quotient.mk'' ℓ₂ = Quotient.mk'' ℓ₁)
      have hg' : permIndexAct g ℓ₁ = blockPermAct h ℓ₂ := hg
      calc expIndexCard ℓ₁
          = expIndexCard (permIndexAct g ℓ₁) := (expIndexCard_permIndexAct g ℓ₁).symm
        _ = expIndexCard (blockPermAct h ℓ₂) := congrArg expIndexCard hg'
        _ = expIndexCard ℓ₂ := expIndexCard_blockPermAct h ℓ₂

@[simp]
theorem doubleOrbitNumDistinct_mk {T k : ℕ} (ℓ : ExpIndex T k) :
    doubleOrbitNumDistinct (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k) : DoubleOrbit T k) =
      expIndexCard ℓ := rfl

theorem doubleOrbitNumDistinct_le_min {T k : ℕ} (Δ : DoubleOrbit T k) :
    doubleOrbitNumDistinct Δ ≤ min T k := by
  induction Δ using Quotient.inductionOn' with | h γ =>
  induction γ using Quotient.inductionOn' with | h ℓ =>
  exact expIndexCard_le_min ℓ

theorem doubleOrbitNumDistinct_pos_of_pos {T k : ℕ} (hk : 0 < k) (Δ : DoubleOrbit T k) :
    0 < doubleOrbitNumDistinct Δ := by
  induction Δ using Quotient.inductionOn' with | h γ =>
  induction γ using Quotient.inductionOn' with | h ℓ =>
  exact expIndexCard_pos_of_pos hk ℓ

/-- Meta-multinomial $\binom{n(\Delta)}{\mathbf{z}(\Delta)}$ of any representative of
$\Delta \in G(k)$. -/
@[expose] def doubleOrbitMetaMultinomial {T k : ℕ} (Δ : DoubleOrbit T k) : ℕ :=
  Quotient.liftOn' Δ
    (fun γ : PermOrbit T k ↦ Quotient.liftOn' γ metaMultinomial
      fun ℓ₁ ℓ₂ ⟨g, hg⟩ ↦ hg ▸ metaMultinomial_permIndexAct g ℓ₂)
    fun γ₁ γ₂ ⟨h, hh⟩ ↦ by
      induction γ₁ using Quotient.inductionOn' with | h ℓ₁ =>
      induction γ₂ using Quotient.inductionOn' with | h ℓ₂ =>
      obtain ⟨g, hg⟩ := Quotient.exact (hh : h • Quotient.mk'' ℓ₂ = Quotient.mk'' ℓ₁)
      have hg' : permIndexAct g ℓ₁ = blockPermAct h ℓ₂ := hg
      calc metaMultinomial ℓ₁
          = metaMultinomial (permIndexAct g ℓ₁) := (metaMultinomial_permIndexAct g ℓ₁).symm
        _ = metaMultinomial (blockPermAct h ℓ₂) := congrArg metaMultinomial hg'
        _ = metaMultinomial ℓ₂ := metaMultinomial_blockPermAct h ℓ₂

@[simp]
theorem doubleOrbitMetaMultinomial_mk {T k : ℕ} (ℓ : ExpIndex T k) :
    doubleOrbitMetaMultinomial
      (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k) : DoubleOrbit T k) =
      metaMultinomial ℓ := rfl

theorem doubleOrbitMetaMultinomial_pos {T k : ℕ} (Δ : DoubleOrbit T k) :
    0 < doubleOrbitMetaMultinomial Δ := by
  induction Δ using Quotient.inductionOn' with | h γ =>
  induction γ using Quotient.inductionOn' with | h ℓ =>
  exact Nat.multinomial_pos _ _

theorem doubleOrbitMetaMultinomial_le_factorial {T k : ℕ} (Δ : DoubleOrbit T k) :
    doubleOrbitMetaMultinomial Δ ≤ (doubleOrbitNumDistinct Δ)! := by
  induction Δ using Quotient.inductionOn' with | h γ =>
  induction γ using Quotient.inductionOn' with | h ℓ =>
  rw [doubleOrbitMetaMultinomial_mk, doubleOrbitNumDistinct_mk]
  have hprod := prod_factorial_metaMult_mul_metaMultinomial ℓ
  have hpos : 1 ≤ ∏ m ∈ metaMultFinset ℓ, (metaMult ℓ m)! :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  exact (Nat.le_mul_of_pos_left _ hpos).trans_eq hprod

/-- Cardinality of the $S_T$-orbit of $[\ell] \in \bar{\mathcal{G}}(k)$ equals
$\binom{T}{n(\ell)} \binom{n(\ell)}{\mathbf{z}(\ell)}$. -/
theorem card_doubleOrbit_eq {T k : ℕ} (ℓ : ExpIndex T k) :
    Fintype.card (MulAction.orbit (Equiv.Perm (Fin T)) (Quotient.mk'' ℓ : PermOrbit T k)) =
      Nat.choose T (expIndexCard ℓ) * metaMultinomial ℓ := by
  have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm (Fin T)) (Quotient.mk'' ℓ : PermOrbit T k)
  have eStab : MulAction.stabilizer (Equiv.Perm (Fin T)) (Quotient.mk'' ℓ : PermOrbit T k) ≃
      { σ : Equiv.Perm (Fin T) // ∀ a : Fin T, expIndexMult ℓ (σ a) = expIndexMult ℓ a } :=
    { toFun := fun ⟨h, hh⟩ ↦ ⟨h, fun t ↦ by
        have hq : (Quotient.mk'' (blockPermAct h ℓ) : PermOrbit T k) = Quotient.mk'' ℓ := hh
        rw [permOrbit_eq_iff_expIndexMult_eq] at hq
        have ht := hq (h t)
        simpa using ht.symm⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨h, by
        change (Quotient.mk'' (blockPermAct h ℓ) : PermOrbit T k) = Quotient.mk'' ℓ
        rw [permOrbit_eq_iff_expIndexMult_eq]
        intro t; rw [expIndexMult_blockPermAct, ← hh (h.symm t)]; simp⟩
      left_inv := fun ⟨h, _⟩ ↦ rfl
      right_inv := fun ⟨h, _⟩ ↦ rfl }
  have hStab : Fintype.card
      (MulAction.stabilizer (Equiv.Perm (Fin T)) (Quotient.mk'' ℓ : PermOrbit T k)) =
      (T - expIndexCard ℓ)! * ∏ m ∈ metaMultFinset ℓ, (metaMult ℓ m)! := by
    rw [Fintype.card_congr eStab]
    have hcard_aux := card_perm_comp_eq_aux (expIndexMult ℓ)
    have hsub : Finset.univ.image (expIndexMult ℓ) ⊆ insert 0 (metaMultFinset ℓ) := by
      intro m hm
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
      by_cases ht : t ∈ expIndexSupport ℓ
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)
      · rw [expIndexMult_eq_zero_of_notMem_support ℓ ht]
        exact Finset.mem_insert_self 0 _
    have hprod_eq :
        ∏ m ∈ Finset.univ.image (expIndexMult ℓ),
          (Finset.univ.filter fun t : Fin T ↦ expIndexMult ℓ t = m).card ! =
        ∏ m ∈ insert 0 (metaMultFinset ℓ),
          (Finset.univ.filter fun t : Fin T ↦ expIndexMult ℓ t = m).card ! := by
      refine Finset.prod_subset hsub fun m _ hm ↦ ?_
      have hfilt : (Finset.univ.filter fun t : Fin T ↦ expIndexMult ℓ t = m) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro htm
        exact hm (htm ▸ Finset.mem_image_of_mem (expIndexMult ℓ) (Finset.mem_univ t))
      rw [hfilt, Finset.card_empty, Nat.factorial_zero]
    have h0_notMem : (0 : ℕ) ∉ metaMultFinset ℓ := fun h0 ↦ by
      obtain ⟨t, ht, htm⟩ := Finset.mem_image.mp h0
      have hpos := (mem_expIndexSupport_iff_pos_mult ℓ t).mp ht
      omega
    have hzero_card : (Finset.univ.filter fun t : Fin T ↦ expIndexMult ℓ t = 0).card =
        T - expIndexCard ℓ := by
      have hfilt_sdiff : (Finset.univ.filter fun t : Fin T ↦ expIndexMult ℓ t = 0) =
          Finset.univ \ expIndexSupport ℓ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          mem_expIndexSupport_iff_pos_mult, not_lt, Nat.le_zero]
      rw [hfilt_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, expIndexCard_eq]
    have hcard_aux' :
        Fintype.card
          { σ : Equiv.Perm (Fin T) // ∀ a : Fin T, expIndexMult ℓ (σ a) = expIndexMult ℓ a } =
        ∏ m ∈ Finset.univ.image (expIndexMult ℓ),
          (Finset.univ.filter fun t : Fin T ↦ expIndexMult ℓ t = m).card ! := by
      convert hcard_aux
    rw [hcard_aux', hprod_eq, Finset.prod_insert h0_notMem, hzero_card]
    congr 1
    refine Finset.prod_congr rfl fun m hm ↦ congrArg Nat.factorial ?_
    have hm_pos : 0 < m := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
      exact (mem_expIndexSupport_iff_pos_mult ℓ t).mp ht
    rw [metaMult_eq]
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_expIndexSupport_iff_pos_mult]
    exact ⟨fun h ↦ ⟨h ▸ hm_pos, h⟩, fun h ↦ h.2⟩
  have hle_T : expIndexCard ℓ ≤ T := (expIndexCard_le_min ℓ).trans (min_le_left _ _)
  have hfac_T : Nat.choose T (expIndexCard ℓ) * (expIndexCard ℓ)! * (T - expIndexCard ℓ)! = T ! :=
    Nat.choose_mul_factorial_mul_factorial hle_T
  rw [← prod_factorial_metaMult_mul_metaMultinomial ℓ] at hfac_T
  have hpos_stab : 0 < (T - expIndexCard ℓ)! * ∏ m ∈ metaMultFinset ℓ, (metaMult ℓ m)! :=
    Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
  rw [hStab, Fintype.card_perm, Fintype.card_fin] at hOS
  refine Nat.mul_right_cancel hpos_stab (hOS.trans ?_)
  rw [← hfac_T]; ring

/-- Cardinality $|\Delta|$ of a double orbit $\Delta \in G(k)$ as an $S_T$-orbit in
$\bar{\mathcal{G}}(k)$. -/
@[expose] def doubleOrbitCard (T : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) : ℕ :=
  Fintype.card (MulAction.orbitRel.Quotient.orbit Δ)

theorem doubleOrbitCard_def (T : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) :
    doubleOrbitCard T Δ = Fintype.card (MulAction.orbitRel.Quotient.orbit Δ) := rfl

@[simp]
theorem doubleOrbitCard_mk {T k : ℕ} (ℓ : ExpIndex T k) :
    doubleOrbitCard T (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k) : DoubleOrbit T k) =
      Nat.choose T (expIndexCard ℓ) * metaMultinomial ℓ := by
  rw [doubleOrbitCard_def]
  have eOrb : MulAction.orbitRel.Quotient.orbit
      (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k) : DoubleOrbit T k) ≃
      MulAction.orbit (Equiv.Perm (Fin T)) (Quotient.mk'' ℓ : PermOrbit T k) :=
    Equiv.subtypeEquivRight fun γ ↦ by
      rw [MulAction.orbitRel.Quotient.mem_orbit, Quotient.eq'', MulAction.orbitRel_apply]
  rw [Fintype.card_congr eOrb]
  exact card_doubleOrbit_eq ℓ

theorem doubleOrbitCard_eq (T : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) :
    doubleOrbitCard T Δ =
      Nat.choose T (doubleOrbitNumDistinct Δ) * doubleOrbitMetaMultinomial Δ := by
  induction Δ using Quotient.inductionOn' with | h γ =>
  induction γ using Quotient.inductionOn' with | h ℓ =>
  exact doubleOrbitCard_mk ℓ

theorem doubleOrbitCard_eq_card_filter (T : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) :
    doubleOrbitCard T Δ =
      (Finset.univ.filter fun γ : PermOrbit T k ↦ Quotient.mk'' γ = Δ).card := by
  rw [doubleOrbitCard_def, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ MulAction.orbitRel.Quotient.mem_orbit)

/-- Canonical projection of `Γ : ExpFactorData T r k` into the double-orbit quotient
`DoubleOrbit T k`. -/
@[expose] def ExpFactorData.toDoubleOrbit {T r k : ℕ} (Γ : ExpFactorData T r k) :
    DoubleOrbit T k :=
  Quotient.mk'' (Quotient.mk'' Γ.index : PermOrbit T k)

theorem ExpFactorData.toDoubleOrbit_def {T r k : ℕ} (Γ : ExpFactorData T r k) :
    Γ.toDoubleOrbit = Quotient.mk'' (Quotient.mk'' Γ.index : PermOrbit T k) := rfl

theorem doubleOrbitNumDistinct_of_toDoubleOrbit {T r k : ℕ} {Γ : ExpFactorData T r k}
    {Δ : DoubleOrbit T k} (hΓ : Γ.toDoubleOrbit = Δ) :
    doubleOrbitNumDistinct Δ = Γ.numDistinct := by
  rw [← hΓ, ExpFactorData.toDoubleOrbit_def, doubleOrbitNumDistinct_mk,
    expFactorData_numDistinct_eq]

theorem doubleOrbitMetaMultinomial_of_toDoubleOrbit {T r k : ℕ} {Γ : ExpFactorData T r k}
    {Δ : DoubleOrbit T k} (hΓ : Γ.toDoubleOrbit = Δ) :
    doubleOrbitMetaMultinomial Δ = metaMultinomial Γ.index := by
  rw [← hΓ, ExpFactorData.toDoubleOrbit_def, doubleOrbitMetaMultinomial_mk]

end SecondGroupAction

/-! ### Multiplicity Profile Sets (Appendix A.4) -/

section MultiplicitySets

/-- Multiplicity profile set $\mathcal{M}(k, l)$ of functions $\kappa : \mathrm{Fin}\, m \to
\mathbb{N}$ summing to $k$ with exactly $l$ strictly positive entries. -/
@[expose] def multSet (m k l : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun κ ↦
    ∑ i : Fin m, κ i = k ∧ (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card = l

theorem multSet_def (m k l : ℕ) :
    multSet m k l =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun κ ↦
        ∑ i : Fin m, κ i = k ∧ (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card = l := rfl

@[simp, grind =]
theorem mem_multSet_iff {m k l : ℕ} {κ : Fin m → ℕ} :
    κ ∈ multSet m k l ↔
      ∑ i : Fin m, κ i = k ∧ (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card = l := by
  simp only [multSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq h.1)

/-- Full multiplicity profile set $\mathcal{M}(k)$ of functions $\kappa : \mathrm{Fin}\, m \to
\mathbb{N}$ summing to $k$. -/
@[expose] def allMultSet (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun κ ↦
    ∑ i : Fin m, κ i = k

theorem allMultSet_def (m k : ℕ) :
    allMultSet m k =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter fun κ ↦
        ∑ i : Fin m, κ i = k := rfl

@[simp, grind =]
theorem mem_allMultSet_iff {m k : ℕ} {κ : Fin m → ℕ} :
    κ ∈ allMultSet m k ↔ ∑ i : Fin m, κ i = k := by
  simp only [allMultSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq h)

theorem multSet_subset_allMultSet (m k l : ℕ) : multSet m k l ⊆ allMultSet m k := by
  intro κ hκ; rw [mem_allMultSet_iff]; exact (mem_multSet_iff.mp hκ).1

theorem multSet_eq_empty_of_gt {m k l : ℕ} (hl : k < l) : multSet m k l = ∅ := by
  ext κ
  simp only [Finset.notMem_empty, iff_false, mem_multSet_iff, not_and]
  intro hsum _
  have hle : (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card ≤ ∑ i : Fin m, κ i := by
    calc (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card
        = ∑ _ ∈ Finset.univ.filter fun i : Fin m ↦ 0 < κ i, 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ 0 < κ i, κ i :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin m, κ i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  omega

theorem multSet_eq_empty_of_zero {m k : ℕ} (hk : 1 ≤ k) : multSet m k 0 = ∅ := by
  ext κ
  simp only [Finset.notMem_empty, iff_false, mem_multSet_iff, not_and, Finset.card_eq_zero]
  intro hsum hfilt
  have hzero : ∑ i : Fin m, κ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
    by_contra hne
    have hmem : i ∈ Finset.univ.filter fun i : Fin m ↦ 0 < κ i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩
    rw [hfilt] at hmem
    exact Finset.notMem_empty i hmem
  omega

theorem pairwiseDisjoint_multSet (m k : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) (multSet m k) := by
  intro l₁ _ l₂ _ hne
  change Disjoint (multSet m k l₁) (multSet m k l₂)
  rw [Finset.disjoint_left]
  intro κ h₁ h₂
  exact hne ((mem_multSet_iff.mp h₁).2.symm.trans (mem_multSet_iff.mp h₂).2)

theorem biUnion_multSet_eq_allMultSet {m k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 k).biUnion (multSet m k) = allMultSet m k := by
  ext κ
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_multSet_iff, mem_allMultSet_iff]
  refine ⟨fun ⟨_, _, hsum, _⟩ ↦ hsum, fun hsum ↦ ?_⟩
  set l := (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card
  refine ⟨l, ⟨?_, ?_⟩, hsum, rfl⟩
  · by_contra hl0
    have hl_zero : l = 0 := by omega
    have hmem : κ ∈ multSet m k 0 := mem_multSet_iff.mpr ⟨hsum, hl_zero⟩
    rw [multSet_eq_empty_of_zero hk] at hmem
    exact Finset.notMem_empty κ hmem
  · by_contra hlk
    have hgt : k < l := by omega
    have hmem : κ ∈ multSet m k l := mem_multSet_iff.mpr ⟨hsum, rfl⟩
    rw [multSet_eq_empty_of_gt hgt] at hmem
    exact Finset.notMem_empty κ hmem

end MultiplicitySets

end arxiv_2412_12413
end Papers
