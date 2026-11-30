From Stdlib Require Import List Strings.Byte.
Import ListNotations.

Fixpoint equal_line (left right : list byte) : bool :=
  match left, right with
  | [], [] => true
  | a :: left_rest, b :: right_rest =>
      if Byte.eqb a b then equal_line left_rest right_rest else false
  | _, _ => false
  end.

Fixpoint distinct_runs (previous : option (list byte)) (lines : list (list byte))
  : list (list byte) :=
  match lines with
  | [] => []
  | line :: rest =>
      let remaining := distinct_runs (Some line) rest in
      match previous with
      | Some last => if equal_line last line then remaining else line :: remaining
      | None => line :: remaining
      end
  end.

(* Lines are complete and are represented without their LF terminator. *)
Definition implements_distinct_runs
    (run : list (list byte) -> list (list byte) -> Prop) : Prop :=
  forall input output, run input output <-> output = distinct_runs None input.
