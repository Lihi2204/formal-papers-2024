module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Dutta, Arnab Bhattacharya, "RSVP:
   Beyond Weisfeiler Lehman Graph Isomorphism Test", arXiv:2409.20157,
   https://arxiv.org/abs/2409.20157. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20157.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Correctness Analysis of RSVP (`arXiv:2409.20157`, Section 2.2)

This module formalizes the isomorphism invariance and one-sided soundness results of Section 2.2 of
Sourav Dutta and Arnab Bhattacharya, *"RSVP: Beyond Weisfeiler Lehman Graph Isomorphism Test"*
(`arXiv:2409.20157`, `main.tex`, lines 274–321):

- **Theorem 1** (`\label{th:prime}`, `main.tex:277-300`):
  `theorem_1_rsvpVertexSig_eq_of_iso` — if `f : G₁ ≃g G₂` is a graph isomorphism mapping
  `v₁` to `v₂ = f v₁`, then `rsvpVertexSig G₁ P v₁ = rsvpVertexSig G₂ P v₂`.
- **Corollary 1** (`\label{cor:iso}`, `main.tex:302-311`):
  `corollary_1_rsvpCertificate_eq_of_iso` — isomorphic graphs have equivalent RSVP certificates
  (`rsvpEquivalent G₁ G₂ P`).
- **Observation (one-sided soundness)** (`main.tex:313-315`):
  `isEmpty_iso_of_rsvpCertificate_ne` — graphs with differing RSVP certificates are guaranteed
  to be non-isomorphic. (The incompleteness half of the Observation is proved in
  `Separations.lean` via the non-isomorphic CFI(`K₄`) pair.)

## Main results

- `Papers.arxiv_2409_20157.deleteVertexIso`
- `Papers.arxiv_2409_20157.rsvpParentSet_map_iso`
- `Papers.arxiv_2409_20157.avpd_map_iso`
- `Papers.arxiv_2409_20157.rsvpPairSig_iso`
- `Papers.arxiv_2409_20157.theorem_1_rsvpVertexSig_eq_of_iso`
- `Papers.arxiv_2409_20157.corollary_1_rsvpCertificate_eq_of_iso`
- `Papers.arxiv_2409_20157.isEmpty_iso_of_rsvpCertificate_ne`
-/

public section

namespace Papers.arxiv_2409_20157

open Finset

variable {V₁ V₂ : Type*}

/-- A graph isomorphism `f : G₁ ≃g G₂` restricts to an isomorphism between vertex-deleted graphs
`G₁ - v₁` and `G₂ - f v₁`. -/
def deleteVertexIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) (v₁ : V₁) :
    deleteVertex G₁ v₁ ≃g deleteVertex G₂ (f v₁) where
  toFun x := ⟨f x.1, fun h ↦ x.2 (f.injective h)⟩
  invFun y := ⟨f.symm y.1, fun h ↦ y.2 (by simpa only [f.apply_symm_apply] using congrArg f h)⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    rw [deleteVertex_adj_iff, deleteVertex_adj_iff]
    exact f.map_adj_iff

theorem deleteVertexIso_apply_val {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂)
    (v₁ : V₁) (x : {u : V₁ // u ≠ v₁}) : (deleteVertexIso f v₁ x).1 = f x.1 := by
  rw [deleteVertexIso]
  rfl

/-- Graph isomorphisms transport the aggregated RSVP parent set `pl_{v₁ → vₜ}(h)` bijectively
(`main.tex:293-297`). -/
theorem rsvpParentSet_map_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) (v₁ vₜ : V₁) (h : ℕ) :
    rsvpParentSet G₂ (f v₁) (f vₜ) h =
      (rsvpParentSet G₁ v₁ vₜ h).map f.toEquiv.toEmbedding := by
  ext q
  obtain ⟨p, rfl⟩ := f.surjective q
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    mem_rsvpParentSet_iff]
  constructor
  · rintro ⟨ht, hp, hadj, s₂, hs₂, hsadj, hreach, hdist⟩
    refine ⟨p, ?_, rfl⟩
    obtain ⟨s₁, rfl⟩ := f.surjective s₂
    have hp₁ : p ≠ v₁ := fun hpeq ↦ hp (congrArg f hpeq)
    have ht₁ : vₜ ≠ v₁ := fun hteq ↦ ht (congrArg f hteq)
    have hs₁ : s₁ ≠ v₁ := fun hseq ↦ hs₂ (congrArg f hseq)
    refine ⟨ht₁, hp₁, f.map_adj_iff.mp hadj, s₁, hs₁, f.map_adj_iff.mp hsadj, ?_, ?_⟩
    · let hIso := deleteVertexIso f v₁
      have hs_eq : hIso ⟨s₁, hs₁⟩ = ⟨f s₁, hs₂⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      have hp_eq : hIso ⟨p, hp₁⟩ = ⟨f p, hp⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      have hr : (deleteVertex G₂ (f v₁)).Reachable (hIso ⟨s₁, hs₁⟩) (hIso ⟨p, hp₁⟩) := by
        rwa [hs_eq, hp_eq]
      have hr' := hr.map hIso.symm.toHom
      have h1 : hIso.symm.toHom (hIso ⟨s₁, hs₁⟩) = ⟨s₁, hs₁⟩ := hIso.symm_apply_apply _
      have h2 : hIso.symm.toHom (hIso ⟨p, hp₁⟩) = ⟨p, hp₁⟩ := hIso.symm_apply_apply _
      rwa [h1, h2] at hr'
    · let hIso := deleteVertexIso f v₁
      have hd := hIso.dist_eq ⟨s₁, hs₁⟩ ⟨p, hp₁⟩
      have hs_eq : hIso ⟨s₁, hs₁⟩ = ⟨f s₁, hs₂⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      have hp_eq : hIso ⟨p, hp₁⟩ = ⟨f p, hp⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      rw [hs_eq, hp_eq] at hd
      omega
  · rintro ⟨p', ⟨ht₁, hp₁, hadj, s₁, hs₁, hsadj, hreach, hdist⟩, hfp⟩
    have hp_eq' : p' = p := f.injective hfp
    rcases hp_eq' with rfl
    have hp₂ : f p' ≠ f v₁ := fun hpeq ↦ hp₁ (f.injective hpeq)
    have ht₂ : f vₜ ≠ f v₁ := fun hteq ↦ ht₁ (f.injective hteq)
    have hs₂ : f s₁ ≠ f v₁ := fun hseq ↦ hs₁ (f.injective hseq)
    refine ⟨ht₂, hp₂, f.map_adj_iff.mpr hadj, f s₁, hs₂, f.map_adj_iff.mpr hsadj, ?_, ?_⟩
    · let hIso := deleteVertexIso f v₁
      have hs_eq : hIso ⟨s₁, hs₁⟩ = ⟨f s₁, hs₂⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      have hp_eq : hIso ⟨p', hp₁⟩ = ⟨f p', hp₂⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      rw [← hs_eq, ← hp_eq]
      exact hreach.map hIso.toHom
    · let hIso := deleteVertexIso f v₁
      have hd := hIso.dist_eq ⟨s₁, hs₁⟩ ⟨p', hp₁⟩
      have hs_eq : hIso ⟨s₁, hs₁⟩ = ⟨f s₁, hs₂⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      have hp_eq : hIso ⟨p', hp₁⟩ = ⟨f p', hp₂⟩ := Subtype.ext (deleteVertexIso_apply_val f v₁ _)
      rw [hs_eq, hp_eq] at hd
      omega

/-- Graph isomorphisms preserve the active hop set `rsvpActiveHops`. -/
theorem rsvpActiveHops_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) (v₁ vₜ : V₁) :
    rsvpActiveHops G₂ (f v₁) (f vₜ) = rsvpActiveHops G₁ v₁ vₜ := by
  ext h
  simp only [mem_rsvpActiveHops_iff, rsvpParentSet_map_iso f v₁ vₜ h, Finset.map_nonempty]

/-- Graph isomorphisms preserve exact rational `avpdQ` (`main.tex:297-298`). -/
theorem avpdQ_map_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂)
    (pl : Finset V₁) : avpdQ G₂ (pl.map f.toEquiv.toEmbedding) = avpdQ G₁ pl := by
  by_cases h0 : pl.card = 0
  · rw [Finset.card_eq_zero.mp h0, Finset.map_empty, avpdQ_empty, avpdQ_empty]
  · by_cases h1 : pl.card = 1
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.map_singleton, avpdQ_singleton, avpdQ_singleton]
    · have h2 : 2 ≤ pl.card := by omega
      have h2' : 2 ≤ (pl.map f.toEquiv.toEmbedding).card := by rwa [Finset.card_map]
      rw [avpdQ_of_two_le G₂ h2', avpdQ_of_two_le G₁ h2, Finset.card_map]
      congr 1
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, f.dist_eq p q]

/-- Graph isomorphisms preserve real-valued `avpd` (`main.tex:297-298`). -/
theorem avpd_map_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂)
    (pl : Finset V₁) : avpd G₂ (pl.map f.toEquiv.toEmbedding) = avpd G₁ pl := by
  rw [avpd_eq_cast, avpd_eq_cast, avpdQ_map_iso]

/-- Graph isomorphisms preserve the rational RSVP pair signature `S(v₁ → vₜ)`
(`main.tex:293-299`). -/
theorem rsvpPairSigQ_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) (P : ℕ → ℕ) (v₁ vₜ : V₁) :
    rsvpPairSigQ G₂ P (f v₁) (f vₜ) = rsvpPairSigQ G₁ P v₁ vₜ := by
  by_cases hne : (rsvpActiveHops G₁ v₁ vₜ).Nonempty
  · have hne₂ : (rsvpActiveHops G₂ (f v₁) (f vₜ)).Nonempty := by
      rwa [rsvpActiveHops_iso f v₁ vₜ]
    rw [rsvpPairSigQ_of_activeHops_nonempty hne₂, rsvpPairSigQ_of_activeHops_nonempty hne,
      rsvpActiveHops_iso f v₁ vₜ]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    rw [rsvpParentSet_map_iso f v₁ vₜ h, avpdQ_map_iso f, Finset.card_map]
  · have hempty₁ : rsvpActiveHops G₁ v₁ vₜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hempty₂ : rsvpActiveHops G₂ (f v₁) (f vₜ) = ∅ := by
      rw [rsvpActiveHops_iso f v₁ vₜ, hempty₁]
    rw [rsvpPairSigQ_of_activeHops_empty hempty₂, rsvpPairSigQ_of_activeHops_empty hempty₁]

/-- Graph isomorphisms preserve the real-valued RSVP pair signature `S(v₁ → vₜ)`
(`main.tex:293-299`). -/
theorem rsvpPairSig_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) (P : ℕ → ℕ) (v₁ vₜ : V₁) :
    rsvpPairSig G₂ P (f v₁) (f vₜ) = rsvpPairSig G₁ P v₁ vₜ := by
  rw [rsvpPairSig_eq_cast, rsvpPairSig_eq_cast, rsvpPairSigQ_iso]

/-- Graph isomorphisms preserve the sorted rational RSVP vertex signature. -/
theorem rsvpVertexSigQ_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) (P : ℕ → ℕ) (v₁ : V₁) :
    rsvpVertexSigQ G₂ P (f v₁) = rsvpVertexSigQ G₁ P v₁ :=
  rsvpVertexSigQ_eq_of_equiv f.toEquiv (rsvpPairSigQ_iso f P v₁)

/-- **Theorem 1 (`\label{th:prime}`, `main.tex:277-300`)**: For any two isomorphic finite graphs
`G₁` and `G₂` with graph isomorphism `f : G₁ ≃g G₂`, corresponding vertices `v₁ ∈ V₁` and
`v₂ = f v₁ ∈ V₂` have identical real-valued RSVP vertex signatures `𝕊(v₁) = 𝕊(v₂)`. -/
theorem theorem_1_rsvpVertexSig_eq_of_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) (P : ℕ → ℕ) (v₁ : V₁) :
    rsvpVertexSig G₁ P v₁ = rsvpVertexSig G₂ P (f v₁) := by
  rw [rsvpVertexSig_eq_iff_q]
  exact (rsvpVertexSigQ_iso f P v₁).symm

/-- **Theorem 1 (`\label{th:prime}`, `main.tex:277-300`)** specialized to the canonical odd-prime
encoding `rsvpPrime : ℕ → ℙ_{≥ 3}`. -/
theorem theorem_1_rsvpVertexSig_eq_of_iso_canon [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) (v₁ : V₁) :
    rsvpVertexSig G₁ rsvpPrime v₁ = rsvpVertexSig G₂ rsvpPrime (f v₁) :=
  theorem_1_rsvpVertexSig_eq_of_iso f rsvpPrime v₁

/-- Graph isomorphisms preserve the rational RSVP graph certificate. -/
theorem rsvpCertificateQ_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ≃g G₂) (P : ℕ → ℕ) :
    rsvpCertificateQ G₁ P = rsvpCertificateQ G₂ P :=
  rsvpCertificateQ_eq_of_equiv f.toEquiv (rsvpVertexSigQ_iso f P)

/-- **Corollary 1 (`\label{cor:iso}`, `main.tex:302-311`)**: If two finite graphs `G₁` and `G₂`
are isomorphic, then their RSVP graph certificates are equivalent (`𝒞(G₁) = 𝒞(G₂)`). -/
theorem corollary_1_rsvpCertificate_eq_of_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h : Nonempty (G₁ ≃g G₂)) (P : ℕ → ℕ) :
    rsvpEquivalent G₁ G₂ P := by
  obtain ⟨f⟩ := h
  rw [rsvpEquivalent_iff, rsvpCertificate_eq_iff_q]
  exact rsvpCertificateQ_iso f P

/-- **Corollary 1 (`\label{cor:iso}`, `main.tex:302-311`)** specialized to the canonical odd-prime
encoding `rsvpPrime`. -/
theorem corollary_1_rsvpCertificate_eq_of_iso_canon [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (h : Nonempty (G₁ ≃g G₂)) :
    rsvpEquivalent G₁ G₂ rsvpPrime :=
  corollary_1_rsvpCertificate_eq_of_iso h rsvpPrime

/-- **Observation — One-sided soundness (`main.tex:313-315`)**: If two finite graphs have distinct
RSVP certificates, then they are provably non-isomorphic (`IsEmpty (G₁ ≃g G₂)`). -/
theorem isEmpty_iso_of_rsvpCertificate_ne [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {P : ℕ → ℕ} (h : rsvpCertificate G₁ P ≠ rsvpCertificate G₂ P) :
    IsEmpty (G₁ ≃g G₂) :=
  ⟨fun f ↦ h (rsvpEquivalent_iff.mp (corollary_1_rsvpCertificate_eq_of_iso ⟨f⟩ P))⟩

/-- **Non-vacuity witness for Theorem 1 & Corollary 1**: on the 6-cycle `C₆`, the rotation
automorphism `i ↦ i + 1 (mod 6)` is a non-trivial isomorphism moving vertex `1` to `2` that
preserves RSVP vertex signatures and yields equivalent certificates under `rsvpPrime`. -/
theorem correctness_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 6)) (f : G ≃g G),
      IsPrimeEncoding rsvpPrime ∧
      f 1 ≠ 1 ∧
      rsvpVertexSig G rsvpPrime 1 = rsvpVertexSig G rsvpPrime (f 1) ∧
      rsvpEquivalent G G rsvpPrime := by
  let C6 : SimpleGraph (Fin 6) :=
    { Adj := fun u v ↦ (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
  let rot : Equiv.Perm (Fin 6) :=
    { toFun := fun i ↦ ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let f : C6 ≃g C6 :=
    { toEquiv := rot
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> decide }
  refine ⟨C6, f, isPrimeEncoding_rsvpPrime, by decide,
    theorem_1_rsvpVertexSig_eq_of_iso_canon f 1,
    corollary_1_rsvpCertificate_eq_of_iso_canon ⟨f⟩⟩

end Papers.arxiv_2409_20157
