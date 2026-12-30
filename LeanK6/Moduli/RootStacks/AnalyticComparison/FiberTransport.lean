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

public import LeanK6.Moduli.RootStacks.Atlases.Transport
public import LeanK6.Rigidity.BoundaryForms.Detection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7800

open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped Classical RealInnerProductSpace CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility
open Moduli Moduli.RootCurve RootForms BoundaryRigidity

variable {m n r : ℕ} [NeZero r] {D : Type} [Groupoid.{0} D] {f : Twisted m r →* Twisted n r}

namespace RootSpace
open Presentations GeneralForms
variable [Fact (2 ≤ m)] [Fact (2 ≤ n)]
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "hn" => (Fact.out : 2 ≤ n)
variable (U : Gluing D (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f) {d d' : D}

theorem arrow_square (γ : d ⟶ d') (x : Room m r) :
    fromCurves.map ((total U).map (𝟙 (point x.base) ×ₘ γ)) ≫ arrow (U.slice d') x =
      arrow (U.slice d) x ≫ (alongPath U.total γ).app (rootPoint x.label.proj) := by
  let α := alongPath U.total γ
  let z := fromCurves.obj (point x.base)
  have h := (rootComparison (m:=n) (r:=r)).arrows.naturality (α.app z)
  change fromCurves.map (toCurves.map (α.app z)) ≫ _ = _ ≫ α.app z at h
  change fromCurves.map (toCurves.map (U.total.map (fromCurves.map (𝟙 (point x.base)) ×ₘ γ))) ≫
      rootComparison.arrows.app _ ≫ (atPoint U.total d').map (atLabel x) =
    (rootComparison.arrows.app _ ≫ (atPoint U.total d).map (atLabel x)) ≫ α.app _
  rw [fromCurves.map_id]
  change fromCurves.map (toCurves.map (α.app z)) ≫ _ = _
  erw [← Category.assoc,h,Category.assoc,Category.assoc,α.naturality (atLabel x)]
  rfl

theorem fiber_transport (E : LocalSystem (rootAtlas n r).Orb) (ss : E.Semisimple) (c : E.H)
    (γ : d ⟶ d') (p : Labelled m r) (v : (stack r hm).K.E) :
    atLift hm (E.pull (atPoint U.total d')) (E.pullH (atPoint U.total d') c) p v =
      E.parallel ((alongPath U.total γ).app (rootPoint p.proj))
        (atLift hm (E.pull (atPoint U.total d)) (E.pullH (atPoint U.total d) c) p v) := by
  let x := Room.home p
  have h := lemma_4_1 (E.pull fromCurves) (from_admissible.semisimple E ss) (E.pullH fromCurves c)
    U γ x.base (identify x v)
  rw [read_label _ E ss,read_label _ E ss,pull_parallel] at h
  have b := congrArg (E.parallel (arrow (U.slice d') x)) h
  erw [E.parallel_T,← E.parallel_comp,arrow_square,E.parallel_comp,E.parallel_T] at b
  exact b

end RootSpace

namespace RootForms.Gluing
variable {hm : 2 ≤ m} {hn : 2 ≤ n} (U : Gluing D hm hn f) {d d' : D}

theorem geometric_along (F G : Slice hm hn f) (hF : F.base = atPoint U.total d)
    (hG : G.base = atPoint U.total d') (γ : d ⟶ d')
    (E : LocalSystem (rootAtlas n r).Orb) (s : E.Semisimple) (b : E.H)
    (p : Labelled m r) (v : (stack r hm).K.E) :
    E.parallel (inv (G.compare p)) (atLift hn E b (G.lift p) (G.direction p v)) =
      E.parallel ((eqToHom hF ≫ alongPath U.total γ ≫ eqToHom hG.symm).app (rootPoint p.proj))
        (atLift hm (E.pull F.base) (E.pullH F.base b) p v) := by
  let : Fact (2 ≤ m) := ⟨hm⟩
  let : Fact (2 ≤ n) := ⟨hn⟩
  rw [← G.pull_target E s,G.pull_source E s]
  suffices ∀ (P Q : (rootAtlas m r).Orb ⥤ (rootAtlas n r).Orb) (h : P = atPoint U.total d)
      (h' : Q = atPoint U.total d'),
      atLift hm (E.pull Q) (E.pullH Q b) p v =
        E.parallel ((eqToHom h ≫ alongPath U.total γ ≫ eqToHom h'.symm).app (rootPoint p.proj))
          (atLift hm (E.pull P) (E.pullH P b) p v) from this F.base G.base hF hG
  intro P Q h h'
  subst P Q
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp]
  exact RootSpace.fiber_transport U E s b γ p v

end RootForms.Gluing
end LeanK6.Divisibility
end
