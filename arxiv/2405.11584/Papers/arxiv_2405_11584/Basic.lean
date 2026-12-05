module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.GrassmannSpace
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Generalized $q$-Kneser Graphs and Threshold Functions

Formalizes the foundational definitions and isomorphism properties of generalized $q$-Kneser
graphs together with the arithmetic threshold functions from Klaus Metsch, "On the treewidth of
generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under standard Lean axioms:

1. **Generalized $q$-Kneser graphs (`qKneserGraph`)**: the simple graph on `k`-dimensional
   subspaces `Grassmann.Slice F V k` where two distinct `k`-subspaces `A` and `B` are adjacent iff
   $\dim_F(A \sqcap B) < t$, together with semilinear/linear congruence (`qKneserGraphCongr`),
   coordinate isomorphism (`qKneserGraphFinEquiv`), projective duality (`qKneserGraphIsoDual`),
   and an explicit non-vacuity edge witness (`exists_adj_qKneserGraph`).
2. **Arithmetic threshold functions (`betaQ`, `epsQ`)**: the auxiliary bound constants $\beta(q)$
   and $\epsilon(q)$ governing the Gaussian $q$-binomial estimates and main treewidth bounds.

## Main declarations

* `Papers.«arxiv-2405.11584».qKneserGraph`, `qKneserGraph_def`, `qKneserGraph_adj`,
  `qKneserGraph_adj_iff`, `qKneserGraph_adj_iff_of_le`: generalized $q$-Kneser graphs and
  adjacency characterizations.
* `Papers.«arxiv-2405.11584».qKneserGraphCongr`, `qKneserGraphCongr_def`,
  `qKneserGraphCongr_apply`, `qKneserGraphCongr_symm_apply`, `qKneserGraphFinEquiv`,
  `qKneserGraphIsoDual`, `qKneserGraphIsoDual_def`, `qKneserGraphIsoDual_apply`,
  `qKneserGraphIsoDual_symm_apply`, `qKneserGraphIsoDual_of_two_mul_le`: vector-space and dual
  isomorphisms of generalized $q$-Kneser graphs.
* `Papers.«arxiv-2405.11584».exists_adj_qKneserGraph`: non-vacuity witness showing two distinct
  $2$-dimensional subspaces of $\mathbb{F}_2^4$ are adjacent in
  `qKneserGraph (ZMod 2) (Fin 4 → ZMod 2) 2 1`.
* `Papers.«arxiv-2405.11584».betaQ`, `betaQ_def`, `betaQ_two`, `betaQ_three`, `betaQ_of_four_le`,
  `epsQ`, `epsQ_def`, `epsQ_two`, `epsQ_three`, `epsQ_four`, `epsQ_of_five_le_of_le_eight`,
  `epsQ_of_nine_le`: paper-specific threshold functions.

## Source correspondence

* Section 1 (Introduction): `qKneserGraph`, `qKneserGraphIsoDual`, `epsQ`.
* Section 3 (A lower bound for the treewidth): `betaQ`.
-/

public section

namespace Papers.arxiv_2405_11584

/-! ### 1. Generalized $q$-Kneser Graphs and Isomorphisms -/

section QKneserGraph

/-- The generalized $q$-Kneser graph on `k`-dimensional subspaces of an `F`-vector space `V`:
two distinct `k`-subspaces `A` and `B` are adjacent if and only if
$\dim_F(A \sqcap B) < t$. -/
@[expose]
def qKneserGraph (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (k t : ℕ) :
    SimpleGraph (Grassmann.Slice F V k) where
  Adj A B := A.1 ≠ B.1 ∧ Module.finrank F ↥(A.1 ⊓ B.1) < t
  symm := ⟨fun A B h ↦ ⟨h.1.symm, by
    have hinf : A.1 ⊓ B.1 = B.1 ⊓ A.1 := inf_comm A.1 B.1
    rw [← hinf]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `qKneserGraph` adjacency. -/
theorem qKneserGraph_def (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (k t : ℕ) :
    (qKneserGraph F V k t).Adj =
      fun (A B : Grassmann.Slice F V k) ↦ A.1 ≠ B.1 ∧ Module.finrank F ↥(A.1 ⊓ B.1) < t :=
  rfl

noncomputable instance instDecidableRelAdjQKneserGraph (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] (k t : ℕ) : DecidableRel (qKneserGraph F V k t).Adj :=
  Classical.decRel _

section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Adjacency predicate of `qKneserGraph F V k t`. -/
theorem qKneserGraph_adj {k t : ℕ} (A B : Grassmann.Slice F V k) :
    (qKneserGraph F V k t).Adj A B ↔
      A.1 ≠ B.1 ∧ Module.finrank F ↥(A.1 ⊓ B.1) < t :=
  Iff.rfl

/-- Characterization of adjacency in `qKneserGraph F V k t`. -/
@[simp, grind =]
theorem qKneserGraph_adj_iff {k t : ℕ} {A B : Grassmann.Slice F V k} :
    (qKneserGraph F V k t).Adj A B ↔
      A.1 ≠ B.1 ∧ Module.finrank F ↥(A.1 ⊓ B.1) < t :=
  Iff.rfl

/-- When $t \le k$, adjacency in `qKneserGraph F V k t` simplifies to
$\dim_F(A \sqcap B) < t$, since $A = B$ implies $\dim_F(A \sqcap B) = k \ge t$. -/
theorem qKneserGraph_adj_iff_of_le {k t : ℕ} (htk : t ≤ k) {A B : Grassmann.Slice F V k} :
    (qKneserGraph F V k t).Adj A B ↔ Module.finrank F ↥(A.1 ⊓ B.1) < t := by
  rw [qKneserGraph_adj_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  rw [heq, inf_idem, B.2] at h
  omega

end

/-- Graph isomorphism between generalized $q$-Kneser graphs induced by a semilinear (in particular,
linear) equivalence `e : V₁ ≃ₛₗ[σ] V₂`. -/
@[expose]
def qKneserGraphCongr {F₁ F₂ V₁ V₂ : Type*} [Field F₁] [Field F₂]
    [AddCommGroup V₁] [Module F₁ V₁] [AddCommGroup V₂] [Module F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V₁ ≃ₛₗ[σ] V₂) (k t : ℕ) :
    qKneserGraph F₁ V₁ k t ≃g qKneserGraph F₂ V₂ k t :=
  have finrank_map : ∀ U : Submodule F₁ V₁,
      Module.finrank F₂ ↥(U.map (e : V₁ →ₛₗ[σ] V₂)) = Module.finrank F₁ U := by
    intro U
    let f : V₁ →ₛₗ[σ] V₂ := (e : V₁ →ₛₗ[σ] V₂)
    let j : U ≃+ ↥(U.map f) :=
      { toFun := fun x ↦ ⟨e x.1, Submodule.mem_map_of_mem x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          have hxe : e.symm y.1 = x := e.symm_apply_eq.mpr hxy.symm
          exact hxe ▸ hx⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun x₁ x₂ ↦ Subtype.ext (e.map_add x₁.1 x₂.1) }
    have hbij : Function.Bijective σ :=
      ⟨σ.injective, fun y ↦ ⟨σ' y, RingHom.congr_fun RingHomInvPair.comp_eq₂ y⟩⟩
    have hsmul : ∀ (r : F₁) (x : U), j (r • x) = σ r • j x := fun r x ↦
      Subtype.ext (e.map_smulₛₗ r x.1)
    have hrank := lift_rank_eq_of_equiv_equiv σ j hbij hsmul
    have hfin := congr_arg Cardinal.toNat hrank
    simp only [Cardinal.toNat_lift] at hfin
    exact hfin.symm
  have finrank_comap : ∀ W : Submodule F₂ V₂,
      Module.finrank F₁ ↥(W.comap (e : V₁ →ₛₗ[σ] V₂)) = Module.finrank F₂ W := by
    intro W
    have hmap : (W.comap (e : V₁ →ₛₗ[σ] V₂)).map (e : V₁ →ₛₗ[σ] V₂) = W :=
      Submodule.map_comap_eq_of_surjective e.surjective W
    rw [← finrank_map (W.comap (e : V₁ →ₛₗ[σ] V₂)), hmap]
  { toEquiv :=
      { toFun := fun A ↦ ⟨A.1.map (e : V₁ →ₛₗ[σ] V₂), (finrank_map A.1).trans A.2⟩
        invFun := fun B ↦ ⟨B.1.comap (e : V₁ →ₛₗ[σ] V₂), (finrank_comap B.1).trans B.2⟩
        left_inv := fun A ↦ Subtype.ext (Submodule.comap_map_eq_of_injective e.injective A.1)
        right_inv := fun B ↦ Subtype.ext (Submodule.map_comap_eq_of_surjective e.surjective B.1) }
    map_rel_iff' := by
      intro A B
      change (qKneserGraph F₂ V₂ k t).Adj
          ⟨A.1.map (e : V₁ →ₛₗ[σ] V₂), _⟩ ⟨B.1.map (e : V₁ →ₛₗ[σ] V₂), _⟩ ↔
        (qKneserGraph F₁ V₁ k t).Adj A B
      rw [qKneserGraph_adj_iff, qKneserGraph_adj_iff]
      let iso := Submodule.orderIsoMapComap e
      have hne_iff : A.1.map (e : V₁ →ₛₗ[σ] V₂) ≠ B.1.map (e : V₁ →ₛₗ[σ] V₂) ↔ A.1 ≠ B.1 :=
        iso.injective.ne_iff
      have hinf_eq :
          A.1.map (e : V₁ →ₛₗ[σ] V₂) ⊓ B.1.map (e : V₁ →ₛₗ[σ] V₂) =
            (A.1 ⊓ B.1).map (e : V₁ →ₛₗ[σ] V₂) :=
        (iso.map_inf A.1 B.1).symm
      rw [hne_iff, hinf_eq, finrank_map (A.1 ⊓ B.1)] }

/-- Definitional expansion of `qKneserGraphCongr` on underlying submodules. -/
theorem qKneserGraphCongr_def {F₁ F₂ V₁ V₂ : Type*} [Field F₁] [Field F₂]
    [AddCommGroup V₁] [Module F₁ V₁] [AddCommGroup V₂] [Module F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V₁ ≃ₛₗ[σ] V₂) (k t : ℕ) (A : Grassmann.Slice F₁ V₁ k) :
    (qKneserGraphCongr e k t A).1 = A.1.map (e : V₁ →ₛₗ[σ] V₂) :=
  rfl

/-- Forward application of `qKneserGraphCongr` on underlying submodules. -/
@[simp, grind =]
theorem qKneserGraphCongr_apply {F₁ F₂ V₁ V₂ : Type*} [Field F₁] [Field F₂]
    [AddCommGroup V₁] [Module F₁ V₁] [AddCommGroup V₂] [Module F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V₁ ≃ₛₗ[σ] V₂) (k t : ℕ) (A : Grassmann.Slice F₁ V₁ k) :
    (qKneserGraphCongr e k t A).1 = A.1.map (e : V₁ →ₛₗ[σ] V₂) :=
  rfl

/-- Inverse application of `qKneserGraphCongr` on underlying submodules. -/
@[simp, grind =]
theorem qKneserGraphCongr_symm_apply {F₁ F₂ V₁ V₂ : Type*} [Field F₁] [Field F₂]
    [AddCommGroup V₁] [Module F₁ V₁] [AddCommGroup V₂] [Module F₂ V₂]
    {σ : F₁ →+* F₂} {σ' : F₂ →+* F₁} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : V₁ ≃ₛₗ[σ] V₂) (k t : ℕ) (B : Grassmann.Slice F₂ V₂ k) :
    ((qKneserGraphCongr e k t).symm B).1 = B.1.comap (e : V₁ →ₛₗ[σ] V₂) :=
  rfl

/-- Canonical graph isomorphism between `qKneserGraph F V k t` and
`qKneserGraph F (Fin n → F) k t` when $\dim_F V = n$. -/
@[expose]
noncomputable def qKneserGraphFinEquiv (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : Module.finrank F V = n) (k t : ℕ) :
    qKneserGraph F V k t ≃g qKneserGraph F (Fin n → F) k t :=
  qKneserGraphCongr
    (LinearEquiv.ofFinrankEq V (Fin n → F) (hn.trans (Module.finrank_fin_fun F).symm)) k t

/-- Projective duality isomorphism between `qKneserGraph F V k t` and
`qKneserGraph F (Module.Dual F V) (n - k) (n + t - 2 * k)` via dual annihilators when
$\dim_F V = n$, $k \le n$, and $2k - t \le n$. In natural-number subtraction, $n - 2k + t$ is
written `n + t - 2 * k` so the parameter remains exact when $2k - t \le n < 2k$. -/
@[expose]
noncomputable def qKneserGraphIsoDual (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n k t : ℕ} (hn : Module.finrank F V = n)
    (hkn : k ≤ n) (h2kt : 2 * k - t ≤ n) :
    qKneserGraph F V k t ≃g qKneserGraph F (Module.Dual F V) (n - k) (n + t - 2 * k) where
  toEquiv :=
    { toFun := fun A ↦ ⟨A.1.dualAnnihilator, by
        have h := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq A.1
        have hA := A.2
        omega⟩
      invFun := fun B ↦ ⟨B.1.dualCoannihilator, by
        have h := _root_.Subspace.finrank_add_finrank_dualCoannihilator_eq B.1
        have hB := B.2
        omega⟩
      left_inv := fun _ ↦ Subtype.ext _root_.Subspace.dualAnnihilator_dualCoannihilator_eq
      right_inv := fun _ ↦ Subtype.ext _root_.Subspace.dualCoannihilator_dualAnnihilator_eq }
  map_rel_iff' := by
    intro A₁ A₂
    change (qKneserGraph F (Module.Dual F V) (n - k) (n + t - 2 * k)).Adj
        ⟨A₁.1.dualAnnihilator, _⟩ ⟨A₂.1.dualAnnihilator, _⟩ ↔
      (qKneserGraph F V k t).Adj A₁ A₂
    rw [qKneserGraph_adj_iff, qKneserGraph_adj_iff]
    have hne_iff : A₁.1.dualAnnihilator ≠ A₂.1.dualAnnihilator ↔ A₁.1 ≠ A₂.1 :=
      _root_.Subspace.dualAnnihilator_inj.ne
    have hinf_eq :
        A₁.1.dualAnnihilator ⊓ A₂.1.dualAnnihilator = (A₁.1 ⊔ A₂.1).dualAnnihilator :=
      (Submodule.dualAnnihilator_sup_eq A₁.1 A₂.1).symm
    rw [hne_iff, hinf_eq]
    refine and_congr_right fun _ ↦ ?_
    have hann := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq (A₁.1 ⊔ A₂.1)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A₁.1 A₂.1
    have hle := Submodule.finrank_le (A₁.1 ⊔ A₂.1)
    have h1 := A₁.2
    have h2 := A₂.2
    have hle2 : 2 * k ≤ n + t := Nat.sub_le_iff_le_add.mp h2kt
    omega

/-- Definitional expansion of `qKneserGraphIsoDual` on underlying subspaces. -/
theorem qKneserGraphIsoDual_def (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n k t : ℕ} (hn : Module.finrank F V = n)
    (hkn : k ≤ n) (h2kt : 2 * k - t ≤ n) (A : Grassmann.Slice F V k) :
    (qKneserGraphIsoDual F V hn hkn h2kt A).1 = A.1.dualAnnihilator :=
  rfl

/-- Forward application of `qKneserGraphIsoDual` on underlying subspaces. -/
@[simp, grind =]
theorem qKneserGraphIsoDual_apply (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n k t : ℕ} (hn : Module.finrank F V = n)
    (hkn : k ≤ n) (h2kt : 2 * k - t ≤ n) (A : Grassmann.Slice F V k) :
    (qKneserGraphIsoDual F V hn hkn h2kt A).1 = A.1.dualAnnihilator :=
  rfl

/-- Inverse application of `qKneserGraphIsoDual` on underlying dual subspaces. -/
@[simp, grind =]
theorem qKneserGraphIsoDual_symm_apply (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n k t : ℕ} (hn : Module.finrank F V = n)
    (hkn : k ≤ n) (h2kt : 2 * k - t ≤ n) (B : Grassmann.Slice F (Module.Dual F V) (n - k)) :
    ((qKneserGraphIsoDual F V hn hkn h2kt).symm B).1 = B.1.dualCoannihilator :=
  rfl

/-- Projective duality isomorphism written with `n - 2 * k + t` when $2k \le n$. -/
@[expose]
noncomputable def qKneserGraphIsoDual_of_two_mul_le (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {n k t : ℕ} (hn : Module.finrank F V = n)
    (hkn : k ≤ n) (h2k : 2 * k ≤ n) :
    qKneserGraph F V k t ≃g qKneserGraph F (Module.Dual F V) (n - k) (n - 2 * k + t) :=
  (Nat.sub_add_comm h2k).symm ▸ qKneserGraphIsoDual F V hn hkn (by omega)

private def coordPlaneF2 (i j : Fin 4) : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  (ZMod 2 ∙ Pi.single i (1 : ZMod 2)) ⊔ (ZMod 2 ∙ Pi.single j (1 : ZMod 2))

private lemma finrank_coordPlaneF2 {i j : Fin 4} (hij : i ≠ j) :
    Module.finrank (ZMod 2) (coordPlaneF2 i j) = 2 := by
  have hi_ne : (Pi.single i (1 : ZMod 2) : Fin 4 → ZMod 2) ≠ 0 := fun h ↦ by
    simpa using congr_fun h i
  have hnot : (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) ∉
      (ZMod 2 ∙ Pi.single i (1 : ZMod 2)) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    simpa [Pi.single_eq_of_ne hij.symm] using congr_fun hc j
  exact (Submodule.finrank_sup_span_singleton hnot).trans
    (by rw [finrank_span_singleton hi_ne])

/-- Non-vacuity edge witness for `qKneserGraph`: over $\mathbb{F}_2$ and $\mathbb{F}_2^4$ with
$k = 2$ and $t = 1$, there exist two distinct $2$-dimensional subspaces adjacent in
`qKneserGraph (ZMod 2) (Fin 4 → ZMod 2) 2 1` ($\dim_{\mathbb{F}_2}(A \sqcap B) < 1$). -/
theorem exists_adj_qKneserGraph :
    ∃ A B : Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 2,
      A ≠ B ∧ (qKneserGraph (ZMod 2) (Fin 4 → ZMod 2) 2 1).Adj A B := by
  let A : Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 2 :=
    ⟨coordPlaneF2 0 1, finrank_coordPlaneF2 (by decide)⟩
  let B : Grassmann.Slice (ZMod 2) (Fin 4 → ZMod 2) 2 :=
    ⟨coordPlaneF2 2 3, finrank_coordPlaneF2 (by decide)⟩
  have hinf : A.1 ⊓ B.1 = ⊥ := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxA, hxB⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨zero_mem _, zero_mem _⟩⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxA
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hxB
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have h0 : (0 : ZMod 2) = a := by simpa using congr_fun hwz 0
    have h1 : (0 : ZMod 2) = b := by simpa using congr_fun hwz 1
    subst h0 h1
    simp
  have hadj : (qKneserGraph (ZMod 2) (Fin 4 → ZMod 2) 2 1).Adj A B := by
    rw [qKneserGraph_adj_iff_of_le (by decide : 1 ≤ 2), hinf, finrank_bot]
    decide
  exact ⟨A, B, (qKneserGraph (ZMod 2) (Fin 4 → ZMod 2) 2 1).ne_of_adj hadj, hadj⟩

end QKneserGraph

/-! ### 2. Threshold Functions `betaQ` and `epsQ` -/

section ThresholdConstants

/-- Auxiliary constant $\beta(q)$ used in Gaussian $q$-binomial upper bounds:
$\beta(2) = 5$, $\beta(3) = 3$, and $\beta(q) = 2$ for $q \ge 4$. -/
@[expose]
def betaQ (q : ℕ) : ℕ := if q = 2 then 5 else if q = 3 then 3 else 2

/-- Definitional expansion of `betaQ`. -/
lemma betaQ_def (q : ℕ) :
    betaQ q = if q = 2 then 5 else if q = 3 then 3 else 2 :=
  rfl

/-- Evaluation $\beta(2) = 5$. -/
@[simp]
lemma betaQ_two : betaQ 2 = 5 :=
  rfl

/-- Evaluation $\beta(3) = 3$. -/
@[simp]
lemma betaQ_three : betaQ 3 = 3 :=
  rfl

/-- Evaluation $\beta(q) = 2$ for all $q \ge 4$. -/
@[simp]
lemma betaQ_of_four_le {q : ℕ} (hq : 4 ≤ q) : betaQ q = 2 := by
  rw [betaQ_def]
  split_ifs <;> omega

/-- Threshold function $\epsilon(q)$ governing the main treewidth theorem for generalized
$q$-Kneser graphs: $\epsilon(2) = 9$, $\epsilon(3) = 3$, $\epsilon(4) = 2$,
$\epsilon(q) = 1$ for $5 \le q \le 8$, and $\epsilon(q) = 0$ for $q \ge 9$. -/
@[expose]
def epsQ (q : ℕ) : ℕ :=
  if q = 2 then 9 else if q = 3 then 3 else if q = 4 then 2 else if q ≤ 8 then 1 else 0

/-- Definitional expansion of `epsQ`. -/
lemma epsQ_def (q : ℕ) :
    epsQ q =
      if q = 2 then 9 else if q = 3 then 3 else if q = 4 then 2 else if q ≤ 8 then 1 else 0 :=
  rfl

/-- Evaluation $\epsilon(2) = 9$. -/
@[simp]
lemma epsQ_two : epsQ 2 = 9 :=
  rfl

/-- Evaluation $\epsilon(3) = 3$. -/
@[simp]
lemma epsQ_three : epsQ 3 = 3 :=
  rfl

/-- Evaluation $\epsilon(4) = 2$. -/
@[simp]
lemma epsQ_four : epsQ 4 = 2 :=
  rfl

/-- Evaluation $\epsilon(q) = 1$ for $5 \le q \le 8$. -/
@[simp]
lemma epsQ_of_five_le_of_le_eight {q : ℕ} (hq5 : 5 ≤ q) (hq8 : q ≤ 8) : epsQ q = 1 := by
  rw [epsQ_def]
  split_ifs <;> omega

/-- Evaluation $\epsilon(q) = 0$ for $q \ge 9$. -/
@[simp]
lemma epsQ_of_nine_le {q : ℕ} (hq : 9 ≤ q) : epsQ q = 0 := by
  rw [epsQ_def]
  split_ifs <;> omega

end ThresholdConstants

end Papers.arxiv_2405_11584
