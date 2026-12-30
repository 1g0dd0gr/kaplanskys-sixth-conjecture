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

public import LeanK6.Moduli.Stacks.FiniteDescent.Match

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

variable {X : Type} [Groupoid.{0} X] {S : Test X}

abbrev upstairs (S : Test X) (E : LocalSystem X) (ss : (E.pull S.map).Semisimple) (z : E.H) :=
  (Point.canonical theory S.metric).lift (E.pull S.map) ss (E.pullH S.map z)

variable (E : LocalSystem X) (ss : (E.pull S.map).Semisimple) (z : E.H)

theorem probe_eq {M : Cover} (t : Model M) (f g : Cover.Map M S.model)
    (hf : t.K.Hol S.metric.K f.map) (hg : t.K.Hol S.metric.K g.map)
    (α : Point.map f ⋙ S.map ⟶ Point.map g ⋙ S.map) {a b : Point M} (w : a ⟶ b) :
    (upstairs S E ss z).val _ _ ((Point.map f).map w) =
      E.T (α.app a) ((upstairs S E ss z).val _ _ ((Point.map g).map w)) := by
  have u := Point.admissible theory t (t:=S.metric) (f:=f) hf
  have v := Point.admissible theory t (t:=S.metric) (f:=g) hg
  have k := Representatives.equivariant u v (E.pull S.map) ss (E.pullH S.map z) (E.forward α)
    (by obtain ⟨b,rfl⟩ := E.class_surjective z; exact E.prism_class α (E.classOf b))
  have e := congrArg (fun h => h.val a b w) k
  change (upstairs S E ss z).val _ _ ((Point.map g).map w) =
    E.parallel (α.app a) ((upstairs S E ss z).val _ _ ((Point.map f).map w)) at e
  rw [e,E.T_parallel]

theorem Matched.compare {a b c d : Point S.model} {p : a ⟶ b} {q : c ⟶ d}
    {l : S.map.obj a ⟶ S.map.obj c} {r : S.map.obj b ⟶ S.map.obj d}
    (h : Matched S p q l r) :
    (upstairs S E ss z).val _ _ p = E.T l ((upstairs S E ss z).val _ _ q) := by
  let H := upstairs S E ss z
  have j : Probe.Basic (E.pull S.map) H := (Probe.harmonic_lift S.metric (E.pull S.map) ss (E.pullH S.map z)).basic
  change H.val _ _ p = E.T l (H.val _ _ q)
  induction h with
  | basic _ hp hq => rw [j _ hp,j _ hq,map_zero]
  | move l r k hl hr =>
    have s := congrArg (H.val _ _) k
    rw [H.property,H.property,j l hl,j r hr,map_zero,add_zero,zero_add] at s
    exact s.symm
  | probe t f g hf hg α w => exact probe_eq E ss z t f g hf hg α w
  | @comp a b c d e f p q u v l m r h k ih ik =>
    rw [H.property,H.property,ih,ik,map_add]
    change _ + E.T (S.map.map p) (E.T m _) = _ + E.T l (E.T (S.map.map u) _)
    rw [← E.comp,← E.comp,h.square]

end LeanK6.Divisibility.FiniteDescent
end

