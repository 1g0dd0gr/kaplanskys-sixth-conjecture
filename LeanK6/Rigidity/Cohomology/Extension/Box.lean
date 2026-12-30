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

public import LeanK6.Rigidity.Cohomology.Extension.Flabby
public import LeanK6.Rigidity.Cohomology.Geometry.SNCAmbient
public import LeanK6.Rigidity.Cohomology.Boxes.Boxes
public import LeanK6.Rigidity.Cohomology.Boxes.Slide

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, line 824. A single cofinal family of boxes in the local Kummer quotient gives
all the vanishings required for Deligne truncation.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Metric
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable (J:Type) [Fintype J] [Nonempty J] (r:ℕ) [NeZero r]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V:Type*} [AddCommGroup V] [Module ℂ V]

scoped instance labelsFintype (J : Type*) [Fintype J] (r : ℕ) [NeZero r] :
    Fintype (Labels J r) := Fintype.ofFinite _

theorem quotient_model :
    Descent (ambientRotation J r (Z:=F)) (powerBox J r F):=
  ⟨ambient_continuous J r,ambient_open J r,ambient_onto J r,ambient_orbit J r⟩

theorem core_closed : IsClosed (center J F):=by
  exact isClosed_eq (ambient_isOpenEmbedding J F).continuous.fst continuous_const

theorem crossing_box (O:Set (Poly J false × F)) (o:IsOpen O)
    (y:Poly J false × F) (k:y∈O∩center J F):
    ∃W:Set (Poly J false × F), IsOpen W ∧ y∈W ∧ W⊆O ∧
      ∀n:ℕ,n+1<2*Fintype.card J→Sound V (powerBox J r F ⁻¹' (W \ center J F)) n:=by
  obtain ⟨W,ow,yw,h,a,b,ap,bp,e⟩:=center_boxes J r F O o y k
  refine ⟨W,ow,yw,h,?_⟩
  intro n hn
  have u:= (ow.sdiff (core_closed J F)).preimage (quotient_model J r F).cont
  apply sound_at_embedding u _ (ambient_isOpenEmbedding J F)
  rw [e]
  exact punctured isOpen_ball (convex_ball _ _) (mem_ball_self ap) isBounded_ball
    isOpen_ball (convex_ball _ _) ⟨_,mem_ball_self bp⟩ isBounded_ball hn

abbrev lifted (W:Set (Poly J false × F)):=powerBox J r F ⁻¹' (W \ center J F)

theorem local_cutoff (ρ:Labels J r→*(V≃ₗ[ℂ]V))
    (O:Set (Poly J false × F)) (o:IsOpen O)
    (y:Poly J false × F) (k:y∈O∩center J F):
    ∃W:Set (Poly J false × F), IsOpen W ∧ y∈W ∧ W⊆O ∧
      ∀n:ℕ,0<n→n<Fintype.card J→
        ∀x:Layer (ambientRotation J r) ρ (lifted J r F W) (n+1),
          boundary _ ρ _ (n+1) x=0 ↔
          ∃z:Layer (ambientRotation J r) ρ (lifted J r F W) n,
            boundary _ ρ _ n z=x:=by
  obtain ⟨W,ow,yw,h,e⟩:=crossing_box (V:=V) J r F O o y k
  refine ⟨W,ow,yw,h,?_⟩
  intro n _ u
  exact exact_layer _ ρ ((quotient_model J r F).anchor _) (e n (by omega))

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
