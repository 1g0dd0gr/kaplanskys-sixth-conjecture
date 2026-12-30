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

public import LeanK6.Rigidity.DiskTransport.Angular

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Collar

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

variable {p : Labelled m r} {hm : 2 ≤ m} {a : Automorphisms p}

theorem flag_turns (hm : 2 ≤ m) (p : Labelled m r) (a : Automorphisms p) :
    (reconstruct p.proj).includeFlags r hm (rootCharacters hm p a) = turns m r a.val := by
  let C := reconstruct p.proj
  let e : project p.proj = C.coord := (reconstruct_coord p.proj).symm
  let w := (Tree.atLabel e).symm a
  have q : C.install r w = turns m r a.val :=
    (Tree.atLabel_turns e w).symm.trans (congrArg (fun u : Automorphisms p =>
      turns m r u.val) ((Tree.atLabel e).apply_symm_apply a))
  exact (congrArg (C.install r) ((C.roots r hm).symm_apply_apply w)).trans q

structure Sweep (hm : 2 ≤ m) (a : Automorphisms p) where
  chart : Moduli.Chart (reconstruct p.proj) p.proj
  frame : Framed (rootCharacters hm p a)
  width : ℝ
  fits : frame.Fits chart width

namespace Sweep

def fromFrame (F : Framed (rootCharacters hm p a)) : Sweep hm a :=
  let c := Classical.choice (chart_exists (reconstruct_coord p.proj).symm)
  ⟨c,F,(F.fits c).choose,(F.fits c).choose_spec⟩

variable (S : Sweep hm a)

def square : Square p.proj ((reconstruct p.proj).includeFlags r hm (rootCharacters hm p a)) :=
  S.frame.loop.square hm S.fits

theorem punctured : S.square.Punctured := S.frame.loop.punctured hm S.fits

theorem rim_smooth (t : I) : S.square.rim t ∈ Set.range Roots.toStable :=
  S.punctured 1 one_ne_zero t

theorem branch (s t : I) (V : (reconstruct p.proj).Node) :
    (reconstruct p.proj).normals (forget (S.square.point (s,t))) V =
      (S.frame.family V).value ((parameter s,t),length S.width (radius s)) ^ r :=
  S.frame.loop.normal hm S.fits s t V

theorem radial {s : I} (h : (s:ℝ) ≤ 1/2) (t : I) (V : (reconstruct p.proj).Node) :
    (reconstruct p.proj).normals (forget (S.square.point (s,t))) V =
      winding (S.frame.index V) t * (S.width * (2 * (s:ℝ)) : ℂ) ^ r := by
  rw [S.branch,(first h).1]
  unfold Framed.family interpolate
  rw [Germ.blend_zero]
  change (lift r (S.frame.index V) t * length S.width (radius s)) ^ r = _
  rw [mul_pow,lift_power,length,(first h).2]
  push_cast
  rfl

theorem rim_normal (t : I) (V : (reconstruct p.proj).Node) :
    (reconstruct p.proj).normals (forget (S.square.rim t)) V =
      (S.frame.germ V).value (t,S.width) ^ r := by
  change (reconstruct p.proj).normals (forget (S.square.point (1,t))) V = _
  rw [S.branch,parameter_one,(second (s:=1) (by norm_num)).1]
  unfold Framed.family interpolate
  rw [Germ.blend_one]
  simp [length]

def code : Twisted m r :=
  root_paths hm p p S.square.transported

theorem read_jump {g : Gauge m r} (h : rotate g p.proj = p.proj) (e : g = turns m r a.val) :
    root_paths hm p p (rootJump g h) = a.val := by
  subst g
  exact root_jump hm a.val (MulAction.mem_stabilizer_iff.mp a.property)

theorem code_eq : S.code = a.val := by
  rw [code,S.square.specializes (S.chart.include_fix hm (rootCharacters hm p a))]
  exact read_jump _ (flag_turns hm p a)

end Sweep

end LeanK6.Divisibility.RootForms.Collar
end
