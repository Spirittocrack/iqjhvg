import typing
try:
    import typing_extensions
    attrs = ['Self', 'NotRequired', 'Required', 'TypeAlias', 'TypeGuard', 'Unpack', 'Literal', 'TypedDict']
    for attr in attrs:
        if not hasattr(typing, attr):
            setattr(typing, attr, getattr(typing_extensions, attr))
except ImportError:
    pass
