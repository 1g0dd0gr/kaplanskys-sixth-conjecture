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

public import LeanK6.Moduli.Stacks.GeneralForms.Existence
public import LeanK6.Moduli.Stacks.GeneralForms.StackRoot
public import LeanK6.Moduli.Stacks.GeneralForms.Cover
public import LeanK6.Moduli.Stacks.GeneralForms.Example

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms


open Spheres Moduli Cochain
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable {m n r : ℕ} [NeZero r] (hm : 2 ≤ m) (hn : 2 ≤ n)


theorem root_existence : Existence (rootTests (r:=r) hm) where
  spans := root_spans hm
  exists_form E ss c := ⟨_,root_tested hm E ss c,(rootCanonical hm).represents E ss c⟩

theorem root_detects : DetectsLoops (rootTests (r:=r) hm) := by
  intro x
  obtain ⟨p,rfl⟩ := (rootResolution hm).onto x
  exact ⟨(),p,rfl,fun g => (rootResolution hm).proj.map_surjective g⟩

theorem root_representative (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (c : E.H) :
    (root_existence hm).canonical.lift E ss c = (rootCanonical hm).lift E ss c :=
  ((root_existence hm).harmonic E ss c).unique (root_tested hm E ss c) (root_spans hm)
    (((root_existence hm).represents E ss c).trans ((rootCanonical hm).represents E ss c).symm)

theorem stack_admissible (F : (rootAtlas m r).Map (rootAtlas n r))
    (u : (roots hm).StackLift (roots hn) F.induced) :
    (rootCanonical hm).Admissible (rootCanonical hn) F.induced := by
  have h := (root_existence hm).admissible (root_existence hn) (root_detects hm) F
    (fun _ => ⟨(),⟨u⟩⟩)
  refine ⟨h.semisimple,?_⟩
  intro E ss c
  rw [← root_representative,← root_representative,h.pull]

section

variable {D : Orbifold.Atlas} (M : Atlas.Family (rootAtlas m r) D (rootAtlas n r))
    (E : LocalSystem (rootAtlas n r).Orb) (ss : E.Semisimple) (z : E.H)
    {d d' : D.Obj} (γ : D.vertex d ⟶ D.vertex d')
    (f : (roots hm).StackLift (roots hn) (M.left d).induced)
    (g : (roots hm).StackLift (roots hn) (M.left d').induced)

include ss f g in
theorem stack_root_lemma_4_1 (p : Labelled m r) (v : (stack r hm).K.E) :
    (roots hm).atModel (E.pull (M.left d').induced) (E.pullH (M.left d').induced z) (modelPoint p) v =
      E.parallel ((M.vertical (rootPoint p.proj)).map γ)
        ((roots hm).atModel (E.pull (M.left d).induced) (E.pullH (M.left d).induced z)
          (modelPoint p) v) :=
  root_transport hm E ss z (stack_admissible hm hn _ f) (stack_admissible hm hn _ g) (M.tracks γ) p v

end


end LeanK6.Divisibility.GeneralForms
end
