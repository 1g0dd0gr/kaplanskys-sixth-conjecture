/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.Cohomology.CoverCohomology
public import LeanK6.Rigidity.Cohomology.Extension.Trace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 824–841. The abelian sheaf of flat sections of the given local system. We
compare the local lifts representing a class in the Leray image with the affine
transport functions of `LocalSystems.Edge`.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Filter Topology

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

open SNC LocalSystems.Edge

universe u v

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

variable {X Y V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module ℂ V] {I : Type v}
  (D : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

def flats : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of ↥(SNC.sections D (U.unop : Set X))
  map f := AddCommGrpCat.ofHom (withinSection D f.unop.le).toAddMonoidHom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem flats_sheaf : TopCat.Presheaf.IsSheaf (X := TopCat.of X) (flats D) := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := TopCat.of X) (flats D)).mpr
  intro A U sf h
  change ∀ i, ↥(SNC.sections D (U i : Set X)) at sf
  have comp (a b : A) (x : X) (ha : x ∈ U a) (hb : x ∈ U b) :
      (sf a).val ⟨x, ha⟩ = (sf b).val ⟨x, hb⟩ :=
    congrArg (fun s : SNC.sections D ((U a ⊓ U b : Opens X) : Set X) =>
      s.val ⟨x, ha, hb⟩) (h a b)
  choose f hf e using fun a => (sf a).property
  let g (x : X) : V := if hx : ∃ a, x ∈ U a then f hx.choose x else 0
  have eg (a : A) (x : X) (hx : x ∈ U a) : g x = f a x := by
    have hx' : ∃ b, x ∈ U b := ⟨a, hx⟩
    unfold g
    rw [dif_pos hx']
    exact (e hx'.choose ⟨x, hx'.choose_spec⟩).symm.trans
      ((comp _ _ _ _ _).trans (e a ⟨x, hx⟩))
  have flat : LocalSystems.Edge.Flat D ((iSup U : Opens X) : Set X) g := by
    intro i x hx hi
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    apply LocalSystems.Edge.Flat.localize D x ha (hf a) _ i hi
    filter_upwards [(U a).isOpen.mem_nhds ha] with y hy
    exact eg a y hy
  let s : SNC.sections D ((iSup U : Opens X) : Set X) := ⟨fun x => g x.val, g, flat, fun _ => rfl⟩
  refine ⟨s, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    funext x
    exact (eg a x.val x.property).trans (e a x).symm
  · intro t ht
    apply Subtype.ext
    funext x
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp x.property
    have e' := congrArg (fun z : SNC.sections D (U a : Set X) => z.val ⟨x.val, ha⟩) (ht a)
    exact e'.trans ((e a _).trans (eg a x.val ha).symm)

/-- The local system with these charts, as a sheaf of abelian groups. -/
def localSystem : Sh X := ⟨flats D, flats_sheaf D⟩

variable (j : C(X, Y))

abbrev directImage : Sh Y := (push j).obj (localSystem D)

theorem derived_of_cover
    (h : ∀ W : Cover Y Y, Subsingleton (LocalSystems.Edge.H1 D j W)) :
    Subsingleton (First (directImage D j)) := by
  apply vanishing_of_changes j
  intro U hU c hc
  let W : Cover Y Y := ⟨fun y => U y, fun y => (U y).isOpen, fun y => ⟨y, hU y⟩⟩
  let s (a b : Y) : SNC.sections D (j ⁻¹' (W.O a ∩ W.O b)) := c a b
  choose f hf e using fun a b => (s a b).property
  have hch : Changes D j W f := by
    refine ⟨hf, ?_⟩
    intro a b d x ha hb hd
    let L := (pre j (U a) ⊓ pre j (U b)) ⊓ pre j (U d)
    have hx : x ∈ L := ⟨⟨ha, hb⟩, hd⟩
    have r := hc a b d L (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
      inf_le_right
    have l := congrArg (fun t : SNC.sections D (L : Set X) => t.val ⟨x, hx⟩) r
    exact (congrArg₂ (· + ·) (e a b ⟨x, ha, hb⟩) (e b d ⟨x, hb, hd⟩)).symm.trans
      (l.trans (e a d ⟨x, ha, hd⟩))
  obtain ⟨v, hv, hh⟩ := (vanishes_iff D j W).mp (h W) f hch
  let t (a : Y) : SNC.sections D (j ⁻¹' W.O a) := ⟨fun x => v a x.val, v a, hv a, fun _ => rfl⟩
  refine ⟨t, ?_⟩
  intro a b
  apply Subtype.ext
  funext x
  exact (e a b x).trans (hh _ _ x.val x.property.1 x.property.2)



/-- In degree one the Leray image consists of cocycles vanishing locally
at every tested loop. The resulting vanishing is for derived sheaf
cohomology on the ambient space. -/
theorem derived_rigid [PathConnectedSpace X] [LocallyPathConnectedSpace X] (o : X)
    (s : Set (FundamentalGroup X o)) (a : Seen j o s) (r : ℕ)
    (N : Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : (FundamentalGroup X o ⧸ N) →* Module.End ℂ E) (rigid : Rigid ρ)
    (inc : Summand (Changes.algebra D o) (ρ.comp (QuotientGroup.mk' N))) :
    Subsingleton (First (directImage D j)) :=
  derived_of_cover D j fun U => vanishing D j U o s a r N rels ord ρ rigid inc

/-- §4.6, lines 823–841. The trace-zero direct image has vanishing
first cohomology for the specified powers, local tests and summand. -/
theorem trace_first [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [FiniteDimensional ℂ V] [Nontrivial V] (o : X)
    (s : Set (FundamentalGroup X o)) (a : Seen j o s) (r : ℕ)
    (N : Subgroup (FundamentalGroup X o)) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : (FundamentalGroup X o ⧸ N) →* Module.End ℂ E) (rigid : Rigid ρ)
    (inc : Summand (Adjoint.adj (Changes.algebra D o)) (ρ.comp (QuotientGroup.mk' N))) :
    Subsingleton (Sheaf.H.{u} (directImage (D.changeGroup (endZero ℂ V)) j) 1) := by
  apply derived_rigid _ j o s a r N rels ord ρ rigid
  rw [trace_adjoint]
  exact inc

end LeanK6.PeriodMaps.Sphere.Geo.Derived
