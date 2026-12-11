module

public import ParseIt
public import Utils.Input

namespace Utils

open ParseIt
open Utils.Input

public abbrev CParser : Type → Type :=
    ParseIt.Parser (Error.Simple CharIterator) CharIterator Char

public def Input.parseFromFiles {α} (day : String) (testSpec : TestSpec) (p : CParser α)
        : IO (Input α) :=
    Input.fromFiles day testSpec p.parseString
