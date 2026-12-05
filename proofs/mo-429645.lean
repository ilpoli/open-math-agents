import OMAStatements.S_mo_429645
import Mathlib

open DihedralGroup

namespace OMA.P429645

abbrev G := DihedralGroup 3

def elems : List G := [r 0, r 1, r 2, sr 0, sr 1, sr 2]

theorem mem_elems : ∀ x : G, x ∈ elems := by decide

def tbl (f : G → G) : List G := elems.map f

theorem tbl_ext (f g : G → G) (h : tbl f = tbl g) : ∀ x, f x = g x := fun x =>
  (List.map_inj_left.mp h) x (mem_elems x)

def stepT (t : List G) (a : G) : List G := List.zipWith (fun y x => y * x * a) t elems

theorem tbl_cons (a0 a : G) (as : List G) :
    tbl (OMA.S_mo_429645.polyEval a0 (a :: as)) =
      stepT (tbl (OMA.S_mo_429645.polyEval a0 as)) a := rfl

def U0 : List (G × List G × List G) := [
  (r 0, [r 0], [r 0, r 1, r 2, sr 0, sr 1, sr 2]),
  (r 0, [r 1], [r 1, r 2, r 0, sr 1, sr 2, sr 0]),
  (r 0, [r 2], [r 2, r 0, r 1, sr 2, sr 0, sr 1]),
  (r 0, [sr 0], [sr 0, sr 2, sr 1, r 0, r 2, r 1]),
  (r 0, [sr 1], [sr 1, sr 0, sr 2, r 1, r 0, r 2]),
  (r 0, [sr 2], [sr 2, sr 1, sr 0, r 2, r 1, r 0]),
  (r 1, [r 0], [r 1, r 2, r 0, sr 2, sr 0, sr 1]),
  (r 1, [r 1], [r 2, r 0, r 1, sr 0, sr 1, sr 2]),
  (r 1, [r 2], [r 0, r 1, r 2, sr 1, sr 2, sr 0]),
  (r 1, [sr 0], [sr 2, sr 1, sr 0, r 1, r 0, r 2]),
  (r 1, [sr 1], [sr 0, sr 2, sr 1, r 2, r 1, r 0]),
  (r 1, [sr 2], [sr 1, sr 0, sr 2, r 0, r 2, r 1]),
  (r 2, [r 0], [r 2, r 0, r 1, sr 1, sr 2, sr 0]),
  (r 2, [r 1], [r 0, r 1, r 2, sr 2, sr 0, sr 1]),
  (r 2, [r 2], [r 1, r 2, r 0, sr 0, sr 1, sr 2]),
  (r 2, [sr 0], [sr 1, sr 0, sr 2, r 2, r 1, r 0]),
  (r 2, [sr 1], [sr 2, sr 1, sr 0, r 0, r 2, r 1]),
  (r 2, [sr 2], [sr 0, sr 2, sr 1, r 1, r 0, r 2]),
  (sr 0, [r 0], [sr 0, sr 1, sr 2, r 0, r 1, r 2]),
  (sr 0, [r 1], [sr 1, sr 2, sr 0, r 1, r 2, r 0]),
  (sr 0, [r 2], [sr 2, sr 0, sr 1, r 2, r 0, r 1]),
  (sr 0, [sr 0], [r 0, r 2, r 1, sr 0, sr 2, sr 1]),
  (sr 0, [sr 1], [r 1, r 0, r 2, sr 1, sr 0, sr 2]),
  (sr 0, [sr 2], [r 2, r 1, r 0, sr 2, sr 1, sr 0]),
  (sr 1, [r 0], [sr 1, sr 2, sr 0, r 2, r 0, r 1]),
  (sr 1, [r 1], [sr 2, sr 0, sr 1, r 0, r 1, r 2]),
  (sr 1, [r 2], [sr 0, sr 1, sr 2, r 1, r 2, r 0]),
  (sr 1, [sr 0], [r 2, r 1, r 0, sr 1, sr 0, sr 2]),
  (sr 1, [sr 1], [r 0, r 2, r 1, sr 2, sr 1, sr 0]),
  (sr 1, [sr 2], [r 1, r 0, r 2, sr 0, sr 2, sr 1]),
  (sr 2, [r 0], [sr 2, sr 0, sr 1, r 1, r 2, r 0]),
  (sr 2, [r 1], [sr 0, sr 1, sr 2, r 2, r 0, r 1]),
  (sr 2, [r 2], [sr 1, sr 2, sr 0, r 0, r 1, r 2]),
  (sr 2, [sr 0], [r 1, r 0, r 2, sr 2, sr 1, sr 0]),
  (sr 2, [sr 1], [r 2, r 1, r 0, sr 0, sr 2, sr 1]),
  (sr 2, [sr 2], [r 0, r 2, r 1, sr 1, sr 0, sr 2])]

def U1 : List (G × List G × List G) := [
  (r 0, [r 0, r 0], [r 0, r 2, r 1, r 0, r 0, r 0]),
  (r 0, [r 1, r 0], [r 1, r 0, r 2, r 1, r 1, r 1]),
  (r 0, [r 2, r 0], [r 2, r 1, r 0, r 2, r 2, r 2]),
  (r 0, [sr 0, r 0], [sr 0, sr 1, sr 2, sr 0, sr 0, sr 0]),
  (r 0, [sr 1, r 0], [sr 1, sr 2, sr 0, sr 1, sr 1, sr 1]),
  (r 0, [sr 2, r 0], [sr 2, sr 0, sr 1, sr 2, sr 2, sr 2]),
  (r 0, [r 0, r 1], [r 1, r 0, r 2, r 2, r 2, r 2]),
  (r 0, [r 1, r 1], [r 2, r 1, r 0, r 0, r 0, r 0]),
  (r 0, [r 2, r 1], [r 0, r 2, r 1, r 1, r 1, r 1]),
  (r 0, [sr 0, r 1], [sr 2, sr 0, sr 1, sr 1, sr 1, sr 1]),
  (r 0, [sr 1, r 1], [sr 0, sr 1, sr 2, sr 2, sr 2, sr 2]),
  (r 0, [sr 2, r 1], [sr 1, sr 2, sr 0, sr 0, sr 0, sr 0]),
  (r 0, [r 0, r 2], [r 2, r 1, r 0, r 1, r 1, r 1]),
  (r 0, [r 1, r 2], [r 0, r 2, r 1, r 2, r 2, r 2]),
  (r 0, [r 2, r 2], [r 1, r 0, r 2, r 0, r 0, r 0]),
  (r 0, [sr 0, r 2], [sr 1, sr 2, sr 0, sr 2, sr 2, sr 2]),
  (r 0, [sr 1, r 2], [sr 2, sr 0, sr 1, sr 0, sr 0, sr 0]),
  (r 0, [sr 2, r 2], [sr 0, sr 1, sr 2, sr 1, sr 1, sr 1]),
  (r 0, [r 0, sr 0], [sr 0, sr 0, sr 0, sr 0, sr 2, sr 1]),
  (r 0, [r 1, sr 0], [sr 1, sr 1, sr 1, sr 1, sr 0, sr 2]),
  (r 0, [r 2, sr 0], [sr 2, sr 2, sr 2, sr 2, sr 1, sr 0]),
  (r 0, [sr 0, sr 0], [r 0, r 0, r 0, r 0, r 1, r 2]),
  (r 0, [sr 1, sr 0], [r 1, r 1, r 1, r 1, r 2, r 0]),
  (r 0, [sr 2, sr 0], [r 2, r 2, r 2, r 2, r 0, r 1]),
  (r 0, [r 0, sr 1], [sr 1, sr 1, sr 1, sr 2, sr 1, sr 0]),
  (r 0, [r 1, sr 1], [sr 2, sr 2, sr 2, sr 0, sr 2, sr 1]),
  (r 0, [r 2, sr 1], [sr 0, sr 0, sr 0, sr 1, sr 0, sr 2]),
  (r 0, [sr 0, sr 1], [r 2, r 2, r 2, r 1, r 2, r 0]),
  (r 0, [sr 1, sr 1], [r 0, r 0, r 0, r 2, r 0, r 1]),
  (r 0, [sr 2, sr 1], [r 1, r 1, r 1, r 0, r 1, r 2]),
  (r 0, [r 0, sr 2], [sr 2, sr 2, sr 2, sr 1, sr 0, sr 2]),
  (r 0, [r 1, sr 2], [sr 0, sr 0, sr 0, sr 2, sr 1, sr 0]),
  (r 0, [r 2, sr 2], [sr 1, sr 1, sr 1, sr 0, sr 2, sr 1]),
  (r 0, [sr 0, sr 2], [r 1, r 1, r 1, r 2, r 0, r 1]),
  (r 0, [sr 1, sr 2], [r 2, r 2, r 2, r 0, r 1, r 2]),
  (r 0, [sr 2, sr 2], [r 0, r 0, r 0, r 1, r 2, r 0])]

def U2 : List (G × List G × List G) := [
  (sr 0, [r 0, r 0], [sr 0, sr 2, sr 1, sr 0, sr 0, sr 0]),
  (sr 0, [r 1, r 0], [sr 1, sr 0, sr 2, sr 1, sr 1, sr 1]),
  (sr 0, [r 2, r 0], [sr 2, sr 1, sr 0, sr 2, sr 2, sr 2]),
  (sr 0, [sr 0, r 0], [r 0, r 1, r 2, r 0, r 0, r 0]),
  (sr 0, [sr 1, r 0], [r 1, r 2, r 0, r 1, r 1, r 1]),
  (sr 0, [sr 2, r 0], [r 2, r 0, r 1, r 2, r 2, r 2]),
  (sr 0, [r 0, r 1], [sr 1, sr 0, sr 2, sr 2, sr 2, sr 2]),
  (sr 0, [r 1, r 1], [sr 2, sr 1, sr 0, sr 0, sr 0, sr 0]),
  (sr 0, [r 2, r 1], [sr 0, sr 2, sr 1, sr 1, sr 1, sr 1]),
  (sr 0, [sr 0, r 1], [r 2, r 0, r 1, r 1, r 1, r 1]),
  (sr 0, [sr 1, r 1], [r 0, r 1, r 2, r 2, r 2, r 2]),
  (sr 0, [sr 2, r 1], [r 1, r 2, r 0, r 0, r 0, r 0]),
  (sr 0, [r 0, r 2], [sr 2, sr 1, sr 0, sr 1, sr 1, sr 1]),
  (sr 0, [r 1, r 2], [sr 0, sr 2, sr 1, sr 2, sr 2, sr 2]),
  (sr 0, [r 2, r 2], [sr 1, sr 0, sr 2, sr 0, sr 0, sr 0]),
  (sr 0, [sr 0, r 2], [r 1, r 2, r 0, r 2, r 2, r 2]),
  (sr 0, [sr 1, r 2], [r 2, r 0, r 1, r 0, r 0, r 0]),
  (sr 0, [sr 2, r 2], [r 0, r 1, r 2, r 1, r 1, r 1]),
  (sr 0, [r 0, sr 0], [r 0, r 0, r 0, r 0, r 2, r 1]),
  (sr 0, [r 1, sr 0], [r 1, r 1, r 1, r 1, r 0, r 2]),
  (sr 0, [r 2, sr 0], [r 2, r 2, r 2, r 2, r 1, r 0]),
  (sr 0, [sr 0, sr 0], [sr 0, sr 0, sr 0, sr 0, sr 1, sr 2]),
  (sr 0, [sr 1, sr 0], [sr 1, sr 1, sr 1, sr 1, sr 2, sr 0]),
  (sr 0, [sr 2, sr 0], [sr 2, sr 2, sr 2, sr 2, sr 0, sr 1]),
  (sr 0, [r 0, sr 1], [r 1, r 1, r 1, r 2, r 1, r 0]),
  (sr 0, [r 1, sr 1], [r 2, r 2, r 2, r 0, r 2, r 1]),
  (sr 0, [r 2, sr 1], [r 0, r 0, r 0, r 1, r 0, r 2]),
  (sr 0, [sr 0, sr 1], [sr 2, sr 2, sr 2, sr 1, sr 2, sr 0]),
  (sr 0, [sr 1, sr 1], [sr 0, sr 0, sr 0, sr 2, sr 0, sr 1]),
  (sr 0, [sr 2, sr 1], [sr 1, sr 1, sr 1, sr 0, sr 1, sr 2]),
  (sr 0, [r 0, sr 2], [r 2, r 2, r 2, r 1, r 0, r 2]),
  (sr 0, [r 1, sr 2], [r 0, r 0, r 0, r 2, r 1, r 0]),
  (sr 0, [r 2, sr 2], [r 1, r 1, r 1, r 0, r 2, r 1]),
  (sr 0, [sr 0, sr 2], [sr 1, sr 1, sr 1, sr 2, sr 0, sr 1]),
  (sr 0, [sr 1, sr 2], [sr 2, sr 2, sr 2, sr 0, sr 1, sr 2]),
  (sr 0, [sr 2, sr 2], [sr 0, sr 0, sr 0, sr 1, sr 2, sr 0])]

def U3 : List (G × List G × List G) := [
  (r 0, [r 0, r 0, r 0], [r 0, r 0, r 0, sr 0, sr 1, sr 2]),
  (r 0, [r 1, r 0, r 0], [r 1, r 1, r 1, sr 1, sr 2, sr 0]),
  (r 0, [r 2, r 0, r 0], [r 2, r 2, r 2, sr 2, sr 0, sr 1]),
  (r 0, [sr 0, r 0, r 0], [sr 0, sr 0, sr 0, r 0, r 2, r 1]),
  (r 0, [sr 1, r 0, r 0], [sr 1, sr 1, sr 1, r 1, r 0, r 2]),
  (r 0, [sr 2, r 0, r 0], [sr 2, sr 2, sr 2, r 2, r 1, r 0]),
  (r 0, [r 0, r 1, r 0], [r 1, r 1, r 1, sr 2, sr 0, sr 1]),
  (r 0, [r 1, r 1, r 0], [r 2, r 2, r 2, sr 0, sr 1, sr 2]),
  (r 0, [r 2, r 1, r 0], [r 0, r 0, r 0, sr 1, sr 2, sr 0]),
  (r 0, [sr 0, r 1, r 0], [sr 2, sr 2, sr 2, r 1, r 0, r 2]),
  (r 0, [sr 1, r 1, r 0], [sr 0, sr 0, sr 0, r 2, r 1, r 0]),
  (r 0, [sr 2, r 1, r 0], [sr 1, sr 1, sr 1, r 0, r 2, r 1]),
  (r 0, [r 0, r 2, r 0], [r 2, r 2, r 2, sr 1, sr 2, sr 0]),
  (r 0, [r 1, r 2, r 0], [r 0, r 0, r 0, sr 2, sr 0, sr 1]),
  (r 0, [r 2, r 2, r 0], [r 1, r 1, r 1, sr 0, sr 1, sr 2]),
  (r 0, [sr 0, r 2, r 0], [sr 1, sr 1, sr 1, r 2, r 1, r 0]),
  (r 0, [sr 1, r 2, r 0], [sr 2, sr 2, sr 2, r 0, r 2, r 1]),
  (r 0, [sr 2, r 2, r 0], [sr 0, sr 0, sr 0, r 1, r 0, r 2]),
  (r 0, [r 0, sr 0, r 0], [sr 0, sr 2, sr 1, r 0, r 1, r 2]),
  (r 0, [r 1, sr 0, r 0], [sr 1, sr 0, sr 2, r 1, r 2, r 0]),
  (r 0, [r 2, sr 0, r 0], [sr 2, sr 1, sr 0, r 2, r 0, r 1]),
  (r 0, [sr 0, sr 0, r 0], [r 0, r 1, r 2, sr 0, sr 2, sr 1]),
  (r 0, [sr 1, sr 0, r 0], [r 1, r 2, r 0, sr 1, sr 0, sr 2]),
  (r 0, [sr 2, sr 0, r 0], [r 2, r 0, r 1, sr 2, sr 1, sr 0]),
  (r 0, [r 0, sr 1, r 0], [sr 1, sr 0, sr 2, r 2, r 0, r 1]),
  (r 0, [r 1, sr 1, r 0], [sr 2, sr 1, sr 0, r 0, r 1, r 2]),
  (r 0, [r 2, sr 1, r 0], [sr 0, sr 2, sr 1, r 1, r 2, r 0]),
  (r 0, [sr 0, sr 1, r 0], [r 2, r 0, r 1, sr 1, sr 0, sr 2]),
  (r 0, [sr 1, sr 1, r 0], [r 0, r 1, r 2, sr 2, sr 1, sr 0]),
  (r 0, [sr 2, sr 1, r 0], [r 1, r 2, r 0, sr 0, sr 2, sr 1]),
  (r 0, [r 0, sr 2, r 0], [sr 2, sr 1, sr 0, r 1, r 2, r 0]),
  (r 0, [r 1, sr 2, r 0], [sr 0, sr 2, sr 1, r 2, r 0, r 1]),
  (r 0, [r 2, sr 2, r 0], [sr 1, sr 0, sr 2, r 0, r 1, r 2]),
  (r 0, [sr 0, sr 2, r 0], [r 1, r 2, r 0, sr 2, sr 1, sr 0]),
  (r 0, [sr 1, sr 2, r 0], [r 2, r 0, r 1, sr 0, sr 2, sr 1]),
  (r 0, [sr 2, sr 2, r 0], [r 0, r 1, r 2, sr 1, sr 0, sr 2])]

def U4 : List (G × List G × List G) := [
  (r 0, [r 0, r 0, sr 0], [sr 0, sr 1, sr 2, r 0, r 2, r 1]),
  (r 0, [r 1, r 0, sr 0], [sr 1, sr 2, sr 0, r 1, r 0, r 2]),
  (r 0, [r 2, r 0, sr 0], [sr 2, sr 0, sr 1, r 2, r 1, r 0]),
  (r 0, [sr 0, r 0, sr 0], [r 0, r 2, r 1, sr 0, sr 1, sr 2]),
  (r 0, [sr 1, r 0, sr 0], [r 1, r 0, r 2, sr 1, sr 2, sr 0]),
  (r 0, [sr 2, r 0, sr 0], [r 2, r 1, r 0, sr 2, sr 0, sr 1]),
  (r 0, [r 0, r 1, sr 0], [sr 1, sr 2, sr 0, r 2, r 1, r 0]),
  (r 0, [r 1, r 1, sr 0], [sr 2, sr 0, sr 1, r 0, r 2, r 1]),
  (r 0, [r 2, r 1, sr 0], [sr 0, sr 1, sr 2, r 1, r 0, r 2]),
  (r 0, [sr 0, r 1, sr 0], [r 2, r 1, r 0, sr 1, sr 2, sr 0]),
  (r 0, [sr 1, r 1, sr 0], [r 0, r 2, r 1, sr 2, sr 0, sr 1]),
  (r 0, [sr 2, r 1, sr 0], [r 1, r 0, r 2, sr 0, sr 1, sr 2]),
  (r 0, [r 0, r 2, sr 0], [sr 2, sr 0, sr 1, r 1, r 0, r 2]),
  (r 0, [r 1, r 2, sr 0], [sr 0, sr 1, sr 2, r 2, r 1, r 0]),
  (r 0, [r 2, r 2, sr 0], [sr 1, sr 2, sr 0, r 0, r 2, r 1]),
  (r 0, [sr 0, r 2, sr 0], [r 1, r 0, r 2, sr 2, sr 0, sr 1]),
  (r 0, [sr 1, r 2, sr 0], [r 2, r 1, r 0, sr 0, sr 1, sr 2]),
  (r 0, [sr 2, r 2, sr 0], [r 0, r 2, r 1, sr 1, sr 2, sr 0]),
  (r 0, [r 0, sr 0, sr 0], [r 0, r 1, r 2, sr 0, sr 0, sr 0]),
  (r 0, [r 1, sr 0, sr 0], [r 1, r 2, r 0, sr 1, sr 1, sr 1]),
  (r 0, [r 2, sr 0, sr 0], [r 2, r 0, r 1, sr 2, sr 2, sr 2]),
  (r 0, [sr 0, sr 0, sr 0], [sr 0, sr 2, sr 1, r 0, r 0, r 0]),
  (r 0, [sr 1, sr 0, sr 0], [sr 1, sr 0, sr 2, r 1, r 1, r 1]),
  (r 0, [sr 2, sr 0, sr 0], [sr 2, sr 1, sr 0, r 2, r 2, r 2]),
  (r 0, [r 0, sr 1, sr 0], [r 1, r 2, r 0, sr 2, sr 2, sr 2]),
  (r 0, [r 1, sr 1, sr 0], [r 2, r 0, r 1, sr 0, sr 0, sr 0]),
  (r 0, [r 2, sr 1, sr 0], [r 0, r 1, r 2, sr 1, sr 1, sr 1]),
  (r 0, [sr 0, sr 1, sr 0], [sr 2, sr 1, sr 0, r 1, r 1, r 1]),
  (r 0, [sr 1, sr 1, sr 0], [sr 0, sr 2, sr 1, r 2, r 2, r 2]),
  (r 0, [sr 2, sr 1, sr 0], [sr 1, sr 0, sr 2, r 0, r 0, r 0]),
  (r 0, [r 0, sr 2, sr 0], [r 2, r 0, r 1, sr 1, sr 1, sr 1]),
  (r 0, [r 1, sr 2, sr 0], [r 0, r 1, r 2, sr 2, sr 2, sr 2]),
  (r 0, [r 2, sr 2, sr 0], [r 1, r 2, r 0, sr 0, sr 0, sr 0]),
  (r 0, [sr 0, sr 2, sr 0], [sr 1, sr 0, sr 2, r 2, r 2, r 2]),
  (r 0, [sr 1, sr 2, sr 0], [sr 2, sr 1, sr 0, r 0, r 0, r 0]),
  (r 0, [sr 2, sr 2, sr 0], [sr 0, sr 2, sr 1, r 1, r 1, r 1])]

def U5 : List (G × List G × List G) := [
  (sr 0, [r 0, r 0, r 0], [sr 0, sr 0, sr 0, r 0, r 1, r 2]),
  (sr 0, [r 1, r 0, r 0], [sr 1, sr 1, sr 1, r 1, r 2, r 0]),
  (sr 0, [r 2, r 0, r 0], [sr 2, sr 2, sr 2, r 2, r 0, r 1]),
  (sr 0, [sr 0, r 0, r 0], [r 0, r 0, r 0, sr 0, sr 2, sr 1]),
  (sr 0, [sr 1, r 0, r 0], [r 1, r 1, r 1, sr 1, sr 0, sr 2]),
  (sr 0, [sr 2, r 0, r 0], [r 2, r 2, r 2, sr 2, sr 1, sr 0]),
  (sr 0, [r 0, r 1, r 0], [sr 1, sr 1, sr 1, r 2, r 0, r 1]),
  (sr 0, [r 1, r 1, r 0], [sr 2, sr 2, sr 2, r 0, r 1, r 2]),
  (sr 0, [r 2, r 1, r 0], [sr 0, sr 0, sr 0, r 1, r 2, r 0]),
  (sr 0, [sr 0, r 1, r 0], [r 2, r 2, r 2, sr 1, sr 0, sr 2]),
  (sr 0, [sr 1, r 1, r 0], [r 0, r 0, r 0, sr 2, sr 1, sr 0]),
  (sr 0, [sr 2, r 1, r 0], [r 1, r 1, r 1, sr 0, sr 2, sr 1]),
  (sr 0, [r 0, r 2, r 0], [sr 2, sr 2, sr 2, r 1, r 2, r 0]),
  (sr 0, [r 1, r 2, r 0], [sr 0, sr 0, sr 0, r 2, r 0, r 1]),
  (sr 0, [r 2, r 2, r 0], [sr 1, sr 1, sr 1, r 0, r 1, r 2]),
  (sr 0, [sr 0, r 2, r 0], [r 1, r 1, r 1, sr 2, sr 1, sr 0]),
  (sr 0, [sr 1, r 2, r 0], [r 2, r 2, r 2, sr 0, sr 2, sr 1]),
  (sr 0, [sr 2, r 2, r 0], [r 0, r 0, r 0, sr 1, sr 0, sr 2]),
  (sr 0, [r 0, sr 0, sr 0], [sr 0, sr 1, sr 2, r 0, r 0, r 0]),
  (sr 0, [r 1, sr 0, sr 0], [sr 1, sr 2, sr 0, r 1, r 1, r 1]),
  (sr 0, [r 2, sr 0, sr 0], [sr 2, sr 0, sr 1, r 2, r 2, r 2]),
  (sr 0, [sr 0, sr 0, sr 0], [r 0, r 2, r 1, sr 0, sr 0, sr 0]),
  (sr 0, [sr 1, sr 0, sr 0], [r 1, r 0, r 2, sr 1, sr 1, sr 1]),
  (sr 0, [sr 2, sr 0, sr 0], [r 2, r 1, r 0, sr 2, sr 2, sr 2]),
  (sr 0, [r 0, sr 1, sr 0], [sr 1, sr 2, sr 0, r 2, r 2, r 2]),
  (sr 0, [r 1, sr 1, sr 0], [sr 2, sr 0, sr 1, r 0, r 0, r 0]),
  (sr 0, [r 2, sr 1, sr 0], [sr 0, sr 1, sr 2, r 1, r 1, r 1]),
  (sr 0, [sr 0, sr 1, sr 0], [r 2, r 1, r 0, sr 1, sr 1, sr 1]),
  (sr 0, [sr 1, sr 1, sr 0], [r 0, r 2, r 1, sr 2, sr 2, sr 2]),
  (sr 0, [sr 2, sr 1, sr 0], [r 1, r 0, r 2, sr 0, sr 0, sr 0]),
  (sr 0, [r 0, sr 2, sr 0], [sr 2, sr 0, sr 1, r 1, r 1, r 1]),
  (sr 0, [r 1, sr 2, sr 0], [sr 0, sr 1, sr 2, r 2, r 2, r 2]),
  (sr 0, [r 2, sr 2, sr 0], [sr 1, sr 2, sr 0, r 0, r 0, r 0]),
  (sr 0, [sr 0, sr 2, sr 0], [r 1, r 0, r 2, sr 2, sr 2, sr 2]),
  (sr 0, [sr 1, sr 2, sr 0], [r 2, r 1, r 0, sr 0, sr 0, sr 0]),
  (sr 0, [sr 2, sr 2, sr 0], [r 0, r 2, r 1, sr 1, sr 1, sr 1])]

def U6 : List (G × List G × List G) := [
  (r 0, [r 0, sr 0, r 0, r 0], [sr 0, sr 1, sr 2, sr 0, sr 2, sr 1]),
  (r 0, [r 1, sr 0, r 0, r 0], [sr 1, sr 2, sr 0, sr 1, sr 0, sr 2]),
  (r 0, [r 2, sr 0, r 0, r 0], [sr 2, sr 0, sr 1, sr 2, sr 1, sr 0]),
  (r 0, [sr 0, sr 0, r 0, r 0], [r 0, r 2, r 1, r 0, r 1, r 2]),
  (r 0, [sr 1, sr 0, r 0, r 0], [r 1, r 0, r 2, r 1, r 2, r 0]),
  (r 0, [sr 2, sr 0, r 0, r 0], [r 2, r 1, r 0, r 2, r 0, r 1]),
  (r 0, [r 0, sr 1, r 0, r 0], [sr 1, sr 2, sr 0, sr 2, sr 1, sr 0]),
  (r 0, [r 1, sr 1, r 0, r 0], [sr 2, sr 0, sr 1, sr 0, sr 2, sr 1]),
  (r 0, [r 2, sr 1, r 0, r 0], [sr 0, sr 1, sr 2, sr 1, sr 0, sr 2]),
  (r 0, [sr 0, sr 1, r 0, r 0], [r 2, r 1, r 0, r 1, r 2, r 0]),
  (r 0, [sr 1, sr 1, r 0, r 0], [r 0, r 2, r 1, r 2, r 0, r 1]),
  (r 0, [sr 2, sr 1, r 0, r 0], [r 1, r 0, r 2, r 0, r 1, r 2]),
  (r 0, [r 0, sr 2, r 0, r 0], [sr 2, sr 0, sr 1, sr 1, sr 0, sr 2]),
  (r 0, [r 1, sr 2, r 0, r 0], [sr 0, sr 1, sr 2, sr 2, sr 1, sr 0]),
  (r 0, [r 2, sr 2, r 0, r 0], [sr 1, sr 2, sr 0, sr 0, sr 2, sr 1]),
  (r 0, [sr 0, sr 2, r 0, r 0], [r 1, r 0, r 2, r 2, r 0, r 1]),
  (r 0, [sr 1, sr 2, r 0, r 0], [r 2, r 1, r 0, r 0, r 1, r 2]),
  (r 0, [sr 2, sr 2, r 0, r 0], [r 0, r 2, r 1, r 1, r 2, r 0]),
  (r 0, [r 0, r 0, sr 0, r 0], [sr 0, sr 0, sr 0, sr 0, sr 0, sr 0]),
  (r 0, [r 1, r 0, sr 0, r 0], [sr 1, sr 1, sr 1, sr 1, sr 1, sr 1]),
  (r 0, [r 2, r 0, sr 0, r 0], [sr 2, sr 2, sr 2, sr 2, sr 2, sr 2]),
  (r 0, [sr 0, r 0, sr 0, r 0], [r 0, r 0, r 0, r 0, r 0, r 0]),
  (r 0, [sr 1, r 0, sr 0, r 0], [r 1, r 1, r 1, r 1, r 1, r 1]),
  (r 0, [sr 2, r 0, sr 0, r 0], [r 2, r 2, r 2, r 2, r 2, r 2]),
  (r 0, [r 0, r 1, sr 0, r 0], [sr 1, sr 1, sr 1, sr 2, sr 2, sr 2]),
  (r 0, [r 1, r 1, sr 0, r 0], [sr 2, sr 2, sr 2, sr 0, sr 0, sr 0]),
  (r 0, [r 2, r 1, sr 0, r 0], [sr 0, sr 0, sr 0, sr 1, sr 1, sr 1]),
  (r 0, [sr 0, r 1, sr 0, r 0], [r 2, r 2, r 2, r 1, r 1, r 1]),
  (r 0, [sr 1, r 1, sr 0, r 0], [r 0, r 0, r 0, r 2, r 2, r 2]),
  (r 0, [sr 2, r 1, sr 0, r 0], [r 1, r 1, r 1, r 0, r 0, r 0]),
  (r 0, [r 0, r 2, sr 0, r 0], [sr 2, sr 2, sr 2, sr 1, sr 1, sr 1]),
  (r 0, [r 1, r 2, sr 0, r 0], [sr 0, sr 0, sr 0, sr 2, sr 2, sr 2]),
  (r 0, [r 2, r 2, sr 0, r 0], [sr 1, sr 1, sr 1, sr 0, sr 0, sr 0]),
  (r 0, [sr 0, r 2, sr 0, r 0], [r 1, r 1, r 1, r 2, r 2, r 2]),
  (r 0, [sr 1, r 2, sr 0, r 0], [r 2, r 2, r 2, r 0, r 0, r 0]),
  (r 0, [sr 2, r 2, sr 0, r 0], [r 0, r 0, r 0, r 1, r 1, r 1])]

def U7 : List (G × List G × List G) := [
  (r 0, [r 0, sr 0, sr 0, r 0], [r 0, r 2, r 1, r 0, r 2, r 1]),
  (r 0, [r 1, sr 0, sr 0, r 0], [r 1, r 0, r 2, r 1, r 0, r 2]),
  (r 0, [r 2, sr 0, sr 0, r 0], [r 2, r 1, r 0, r 2, r 1, r 0]),
  (r 0, [sr 0, sr 0, sr 0, r 0], [sr 0, sr 1, sr 2, sr 0, sr 1, sr 2]),
  (r 0, [sr 1, sr 0, sr 0, r 0], [sr 1, sr 2, sr 0, sr 1, sr 2, sr 0]),
  (r 0, [sr 2, sr 0, sr 0, r 0], [sr 2, sr 0, sr 1, sr 2, sr 0, sr 1]),
  (r 0, [r 0, sr 1, sr 0, r 0], [r 1, r 0, r 2, r 2, r 1, r 0]),
  (r 0, [r 1, sr 1, sr 0, r 0], [r 2, r 1, r 0, r 0, r 2, r 1]),
  (r 0, [r 2, sr 1, sr 0, r 0], [r 0, r 2, r 1, r 1, r 0, r 2]),
  (r 0, [sr 0, sr 1, sr 0, r 0], [sr 2, sr 0, sr 1, sr 1, sr 2, sr 0]),
  (r 0, [sr 1, sr 1, sr 0, r 0], [sr 0, sr 1, sr 2, sr 2, sr 0, sr 1]),
  (r 0, [sr 2, sr 1, sr 0, r 0], [sr 1, sr 2, sr 0, sr 0, sr 1, sr 2]),
  (r 0, [r 0, sr 2, sr 0, r 0], [r 2, r 1, r 0, r 1, r 0, r 2]),
  (r 0, [r 1, sr 2, sr 0, r 0], [r 0, r 2, r 1, r 2, r 1, r 0]),
  (r 0, [r 2, sr 2, sr 0, r 0], [r 1, r 0, r 2, r 0, r 2, r 1]),
  (r 0, [sr 0, sr 2, sr 0, r 0], [sr 1, sr 2, sr 0, sr 2, sr 0, sr 1]),
  (r 0, [sr 1, sr 2, sr 0, r 0], [sr 2, sr 0, sr 1, sr 0, sr 1, sr 2]),
  (r 0, [sr 2, sr 2, sr 0, r 0], [sr 0, sr 1, sr 2, sr 1, sr 2, sr 0]),
  (r 0, [r 0, r 0, r 0, sr 0], [sr 0, sr 2, sr 1, sr 0, sr 2, sr 1]),
  (r 0, [r 1, r 0, r 0, sr 0], [sr 1, sr 0, sr 2, sr 1, sr 0, sr 2]),
  (r 0, [r 2, r 0, r 0, sr 0], [sr 2, sr 1, sr 0, sr 2, sr 1, sr 0]),
  (r 0, [sr 0, r 0, r 0, sr 0], [r 0, r 1, r 2, r 0, r 1, r 2]),
  (r 0, [sr 1, r 0, r 0, sr 0], [r 1, r 2, r 0, r 1, r 2, r 0]),
  (r 0, [sr 2, r 0, r 0, sr 0], [r 2, r 0, r 1, r 2, r 0, r 1]),
  (r 0, [r 0, r 1, r 0, sr 0], [sr 1, sr 0, sr 2, sr 2, sr 1, sr 0]),
  (r 0, [r 1, r 1, r 0, sr 0], [sr 2, sr 1, sr 0, sr 0, sr 2, sr 1]),
  (r 0, [r 2, r 1, r 0, sr 0], [sr 0, sr 2, sr 1, sr 1, sr 0, sr 2]),
  (r 0, [sr 0, r 1, r 0, sr 0], [r 2, r 0, r 1, r 1, r 2, r 0]),
  (r 0, [sr 1, r 1, r 0, sr 0], [r 0, r 1, r 2, r 2, r 0, r 1]),
  (r 0, [sr 2, r 1, r 0, sr 0], [r 1, r 2, r 0, r 0, r 1, r 2]),
  (r 0, [r 0, r 2, r 0, sr 0], [sr 2, sr 1, sr 0, sr 1, sr 0, sr 2]),
  (r 0, [r 1, r 2, r 0, sr 0], [sr 0, sr 2, sr 1, sr 2, sr 1, sr 0]),
  (r 0, [r 2, r 2, r 0, sr 0], [sr 1, sr 0, sr 2, sr 0, sr 2, sr 1]),
  (r 0, [sr 0, r 2, r 0, sr 0], [r 1, r 2, r 0, r 2, r 0, r 1]),
  (r 0, [sr 1, r 2, r 0, sr 0], [r 2, r 0, r 1, r 0, r 1, r 2]),
  (r 0, [sr 2, r 2, r 0, sr 0], [r 0, r 1, r 2, r 1, r 2, r 0])]

def U8 : List (G × List G × List G) := [
  (sr 0, [r 0, sr 0, r 0, r 0], [r 0, r 1, r 2, r 0, r 2, r 1]),
  (sr 0, [r 1, sr 0, r 0, r 0], [r 1, r 2, r 0, r 1, r 0, r 2]),
  (sr 0, [r 2, sr 0, r 0, r 0], [r 2, r 0, r 1, r 2, r 1, r 0]),
  (sr 0, [sr 0, sr 0, r 0, r 0], [sr 0, sr 2, sr 1, sr 0, sr 1, sr 2]),
  (sr 0, [sr 1, sr 0, r 0, r 0], [sr 1, sr 0, sr 2, sr 1, sr 2, sr 0]),
  (sr 0, [sr 2, sr 0, r 0, r 0], [sr 2, sr 1, sr 0, sr 2, sr 0, sr 1]),
  (sr 0, [r 0, sr 1, r 0, r 0], [r 1, r 2, r 0, r 2, r 1, r 0]),
  (sr 0, [r 1, sr 1, r 0, r 0], [r 2, r 0, r 1, r 0, r 2, r 1]),
  (sr 0, [r 2, sr 1, r 0, r 0], [r 0, r 1, r 2, r 1, r 0, r 2]),
  (sr 0, [sr 0, sr 1, r 0, r 0], [sr 2, sr 1, sr 0, sr 1, sr 2, sr 0]),
  (sr 0, [sr 1, sr 1, r 0, r 0], [sr 0, sr 2, sr 1, sr 2, sr 0, sr 1]),
  (sr 0, [sr 2, sr 1, r 0, r 0], [sr 1, sr 0, sr 2, sr 0, sr 1, sr 2]),
  (sr 0, [r 0, sr 2, r 0, r 0], [r 2, r 0, r 1, r 1, r 0, r 2]),
  (sr 0, [r 1, sr 2, r 0, r 0], [r 0, r 1, r 2, r 2, r 1, r 0]),
  (sr 0, [r 2, sr 2, r 0, r 0], [r 1, r 2, r 0, r 0, r 2, r 1]),
  (sr 0, [sr 0, sr 2, r 0, r 0], [sr 1, sr 0, sr 2, sr 2, sr 0, sr 1]),
  (sr 0, [sr 1, sr 2, r 0, r 0], [sr 2, sr 1, sr 0, sr 0, sr 1, sr 2]),
  (sr 0, [sr 2, sr 2, r 0, r 0], [sr 0, sr 2, sr 1, sr 1, sr 2, sr 0]),
  (r 0, [r 0, sr 0, sr 0, r 0, r 0], [r 0, r 0, r 0, sr 0, sr 0, sr 0]),
  (r 0, [r 1, sr 0, sr 0, r 0, r 0], [r 1, r 1, r 1, sr 1, sr 1, sr 1]),
  (r 0, [r 2, sr 0, sr 0, r 0, r 0], [r 2, r 2, r 2, sr 2, sr 2, sr 2]),
  (r 0, [sr 0, sr 0, sr 0, r 0, r 0], [sr 0, sr 0, sr 0, r 0, r 0, r 0]),
  (r 0, [sr 1, sr 0, sr 0, r 0, r 0], [sr 1, sr 1, sr 1, r 1, r 1, r 1]),
  (r 0, [sr 2, sr 0, sr 0, r 0, r 0], [sr 2, sr 2, sr 2, r 2, r 2, r 2]),
  (r 0, [r 0, sr 1, sr 0, r 0, r 0], [r 1, r 1, r 1, sr 2, sr 2, sr 2]),
  (r 0, [r 1, sr 1, sr 0, r 0, r 0], [r 2, r 2, r 2, sr 0, sr 0, sr 0]),
  (r 0, [r 2, sr 1, sr 0, r 0, r 0], [r 0, r 0, r 0, sr 1, sr 1, sr 1]),
  (r 0, [sr 0, sr 1, sr 0, r 0, r 0], [sr 2, sr 2, sr 2, r 1, r 1, r 1]),
  (r 0, [sr 1, sr 1, sr 0, r 0, r 0], [sr 0, sr 0, sr 0, r 2, r 2, r 2]),
  (r 0, [sr 2, sr 1, sr 0, r 0, r 0], [sr 1, sr 1, sr 1, r 0, r 0, r 0]),
  (r 0, [r 0, sr 2, sr 0, r 0, r 0], [r 2, r 2, r 2, sr 1, sr 1, sr 1]),
  (r 0, [r 1, sr 2, sr 0, r 0, r 0], [r 0, r 0, r 0, sr 2, sr 2, sr 2]),
  (r 0, [r 2, sr 2, sr 0, r 0, r 0], [r 1, r 1, r 1, sr 0, sr 0, sr 0]),
  (r 0, [sr 0, sr 2, sr 0, r 0, r 0], [sr 1, sr 1, sr 1, r 2, r 2, r 2]),
  (r 0, [sr 1, sr 2, sr 0, r 0, r 0], [sr 2, sr 2, sr 2, r 0, r 0, r 0]),
  (r 0, [sr 2, sr 2, sr 0, r 0, r 0], [sr 0, sr 0, sr 0, r 1, r 1, r 1])]


def U : List (G × List G × List G) := U0 ++ (U1 ++ (U2 ++ (U3 ++ (U4 ++ (U5 ++ (U6 ++ (U7 ++ U8)))))))

def T : List (List G) := U.map (fun w => w.2.2)

theorem U_ok0 : ∀ w ∈ U0, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed0 : ∀ w ∈ U0, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok1 : ∀ w ∈ U1, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed1 : ∀ w ∈ U1, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok2 : ∀ w ∈ U2, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed2 : ∀ w ∈ U2, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok3 : ∀ w ∈ U3, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed3 : ∀ w ∈ U3, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok4 : ∀ w ∈ U4, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed4 : ∀ w ∈ U4, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok5 : ∀ w ∈ U5, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed5 : ∀ w ∈ U5, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok6 : ∀ w ∈ U6, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed6 : ∀ w ∈ U6, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok7 : ∀ w ∈ U7, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed7 : ∀ w ∈ U7, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel

theorem U_ok8 : ∀ w ∈ U8, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 := by decide +kernel

theorem closed8 : ∀ w ∈ U8, ∀ a ∈ elems, stepT w.2.2 a ∈ T := by decide +kernel


theorem U_ok : ∀ w ∈ U, tbl (OMA.S_mo_429645.polyEval w.1 w.2.1) = w.2.2 ∧
    1 ≤ w.2.1.length ∧ w.2.1.length ≤ 6 :=
  List.forall_mem_append.mpr ⟨U_ok0, List.forall_mem_append.mpr ⟨U_ok1, List.forall_mem_append.mpr ⟨U_ok2, List.forall_mem_append.mpr ⟨U_ok3, List.forall_mem_append.mpr ⟨U_ok4, List.forall_mem_append.mpr ⟨U_ok5, List.forall_mem_append.mpr ⟨U_ok6, List.forall_mem_append.mpr ⟨U_ok7, U_ok8⟩⟩⟩⟩⟩⟩⟩⟩

theorem closedU : ∀ w ∈ U, ∀ a ∈ elems, stepT w.2.2 a ∈ T :=
  List.forall_mem_append.mpr ⟨closed0, List.forall_mem_append.mpr ⟨closed1, List.forall_mem_append.mpr ⟨closed2, List.forall_mem_append.mpr ⟨closed3, List.forall_mem_append.mpr ⟨closed4, List.forall_mem_append.mpr ⟨closed5, List.forall_mem_append.mpr ⟨closed6, List.forall_mem_append.mpr ⟨closed7, closed8⟩⟩⟩⟩⟩⟩⟩⟩

theorem closed : ∀ t ∈ T, ∀ a ∈ elems, stepT t a ∈ T := by
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact closedU w hw

theorem base : ∀ a0 ∈ elems, ∀ a ∈ elems, tbl (OMA.S_mo_429645.polyEval a0 [a]) ∈ T := by
  decide +kernel

theorem inv (a0 : G) : ∀ as : List G, as ≠ [] → tbl (OMA.S_mo_429645.polyEval a0 as) ∈ T
  | [], h => absurd rfl h
  | [a], _ => base a0 (mem_elems a0) a (mem_elems a)
  | a :: b :: as, _ => by
    rw [tbl_cons]
    exact closed _ (inv a0 (b :: as) (List.cons_ne_nil _ _)) a (mem_elems a)

end OMA.P429645

theorem OMA.solution : type_of% @OMA.S_mo_429645.main := by
  intro a0 as has
  obtain ⟨w, hw, he⟩ := List.mem_map.mp (OMA.P429645.inv a0 as has)
  obtain ⟨h1, h2, h3⟩ := OMA.P429645.U_ok w hw
  refine ⟨w.1, w.2.1, h2, ?_, ?_⟩
  · rw [DihedralGroup.card]; omega
  · exact OMA.P429645.tbl_ext _ _ (he.symm.trans h1.symm)
