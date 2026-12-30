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

public import LeanK6.Moduli.RootStacks.Equations.SewSection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Orbifold Grafted

theorem scale_one (hm : 2 ≤ m) {T U : Tree m}
    {u : Coarse T ℂ} {v : Coarse U ℂ} (e : u.Common v) {x : Stable m 1} (f : forget x = u.curve) :
    scale hm T U x 1 = fun k => (e.weight hm k : ℂ) := by
  have a : x ∈ T.vicinity := mem_locus.mp (f.symm ▸ u.curve_mem)
  have b : x ∈ U.vicinity := mem_locus.mp (by
    rw [f,← Coarse.Common.complex.mp e]; exact v.curve_mem)
  funext k
  rw [← pow_one (scale _ _ _ _ _ _),scale_power hm a b,f,e.weight_complex]

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


namespace Line
variable {G' : Tree n} {k : Index n} (l : Line J k) (h : Grafted J C D G) (h' : Grafted J C' D' G')

theorem weight_complex {x : Coarse C ℂ} {y : Coarse D ℂ} {x' : Coarse C' ℂ} {y' : Coarse D' ℂ}
    (b : x.Common x') (c : y.Common y') :
    (weld_common h h' b c).weight hn k * (l.corr h').val x' y' =
      (l.corr h).val x y * l.role.eval (b.weight ht) (c.weight hs) := by
  obtain ⟨u,e⟩ := forget_surjective 1 x.curve
  obtain ⟨v,d⟩ := forget_surjective 1 y.curve
  have e' := e.trans (Coarse.Common.complex.mp b).symm
  have d' := d.trans (Coarse.Common.complex.mp c).symm
  have a : u ∈ C.vicinity := mem_locus.mp (e.symm ▸ x.curve_mem)
  have j : v ∈ D.vicinity := mem_locus.mp (d.symm ▸ y.curve_mem)
  have a' : u ∈ C'.vicinity := mem_locus.mp (e'.symm ▸ x'.curve_mem)
  have j' : v ∈ D'.vicinity := mem_locus.mp (d'.symm ▸ y'.curve_mem)
  have w : forget (J.graft u v) = (weld h x y).curve := by rw [graft_forget,weld_complex,e,d]
  have g := l.motion h h' a j a' j' (rotate_one _) (rotate_one _)
  have p := (l.corr h).power u v x y e d
  have p' := (l.corr h').power u v x' y' e' d'
  rw [pow_one] at p p'
  have t : graftGauge J (1 : Gauge t 1) 1 = 1 := map_one (gaugeClutch J 1)
  rw [t,scale_one hn (weld_common h h' b c) w,scale_one ht b e,scale_one hs c d,p,p'] at g
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Role.val]
  exact g

variable {x : Coarse C R} {y : Coarse D R} {x' : Coarse C' R} {y' : Coarse D' R}

def lhs (b : x.Common x') (c : y.Common y') : Rˣ :=
  (weld_common h h' b c).weight hn k * (l.corr h').val x' y'

def rhs (b : x.Common x') (c : y.Common y') : Rˣ :=
  (l.corr h).val x y * l.role.eval (b.weight ht) (c.weight hs)

theorem lhs_map (f : R →+* S) (b : x.Common x') (c : y.Common y') :
    Units.map f.toMonoidHom (l.lhs h h' b c) = l.lhs h h' (b.push f) (c.push f) := by
  rw [lhs,lhs,map_mul,Coarse.Common.weight_push,GluingFactor.natural]
  congr 2 <;> exact weld_map _ _ _ _

theorem rhs_map (f : R →+* S) (b : x.Common x') (c : y.Common y') :
    Units.map f.toMonoidHom (l.rhs h b c) = l.rhs h (b.push f) (c.push f) := by
  rw [rhs,rhs,map_mul,GluingFactor.natural,Role.map]
  exact congrArg (fun z => _ * z) (congrArg₂ l.role.eval
    (funext fun i => b.weight_push f ht i) (funext fun i => c.weight_push f hs i))

theorem weight (b : x.Common x') (c : y.Common y') :
    (weld_common h h' b c).weight hn k * (l.corr h').val x' y' =
      (l.corr h).val x y * l.role.eval (b.weight ht) (c.weight hs) := by
  obtain ⟨A,_,_,d,u,v,u',v',a,o,f,rfl,rfl,rfl,rfl⟩ := generic_common b c
  have e : l.lhs h h' a o = l.rhs h a o := by
    apply Units.ext
    apply d.equal
    intro g
    exact congrArg Units.val ((l.lhs_map h h' g a o).trans
      ((l.weight_complex h h' (a.push g) (o.push g)).trans (l.rhs_map h g a o).symm))
  exact (l.lhs_map h h' f a o).symm.trans ((congrArg (Units.map f.toMonoidHom) e).trans
    (l.rhs_map h f a o))

end Line

end Sew

end LeanK6.Divisibility.RootAlgebra
end
